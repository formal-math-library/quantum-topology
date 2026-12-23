/-
Folds carry orientations to their push-forwards.
-/
import Canon.Lemmas.DefectTQFT.PL.Fold
import Canon.Lemmas.DefectTQFT.Pachner.Away.Cone
import Canon.DefectTQFT.Proofs.PL.Chains.AwayFinsupp

/-!
# Orientations along folds

Let the completion of a complex by the cone on its faces in `P` have spheres as the links of its
vertices other than the apex. Then a fold is a chain of bistellar moves that avoid the apex and
take each cycle to its push-forward along the map of the fold, and each cycle of the image is such
a push-forward. Each exchange carries a cycle in one way only, and a push-forward along the map
agrees with the cycle away from the faces exchanged.

* `DefectTQFT.CarriesPush`: the conclusion.
* `DefectTQFT.Folds.carriesPush`: folds have it.
-/

open Finset Function Pachner DefectTQFT.Away
open Canon.Stellar (IsCycle push push_push push_congr exists_of_mem_support_push)

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {P : Finset V} {K : Set (Finset V)} {f : V → V} {n : ℕ}

/-- Moves away from the apex take each cycle of the completion of `K` to its push-forward along
`f`, and every cycle of the image comes from one. -/
def CarriesPush (P : Finset V) (n : ℕ) (K : Set (Finset V)) (f : V → V) : Prop :=
  Moves none (n + 1) (coned (P : Set V) K) (coned P (rename f K)) ∧
    (∀ c : (Fin (n + 1) → Option V) →₀ ℤ, IsCycle (coned P K) c →
      SignedMoves none n (coned P K, c) (coned P (rename f K), push (Option.map f) c)) ∧
    ∀ c' : (Fin (n + 1) → Option V) →₀ ℤ, IsCycle (coned P (rename f K)) c' →
      ∃ c, IsCycle (coned P K) c ∧ push (Option.map f) c = c'

/-- A map that fixes `P` maps the completion into that of the image. -/
theorem image_map_mem_coned (hfix : ∀ x ∈ P, x ∈ vertexSet K → f x = x) (hK : IsFiniteComplex K)
    {s : Finset (Option V)} (hs : s ∈ coned (P : Set V) K) :
    s.image (Option.map f) ∈ coned (P : Set V) (rename f K) := by
  have e : eraseNone (s.image (Option.map f)) = (eraseNone s).image f := by
    ext y
    simp only [mem_eraseNone, mem_image]
    constructor
    · rintro ⟨o, ho, he⟩
      obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 he
      exact ⟨x, ho, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨some x, hx, rfl⟩
  refine ⟨e ▸ ⟨_, hs.1, rfl⟩, fun hn => ?_⟩
  obtain ⟨o, ho, he⟩ := mem_image.1 hn
  rw [e, coe_image]
  rintro _ ⟨x, hx, rfl⟩
  have hxP := hs.2 (Option.map_eq_none_iff.1 he ▸ ho) hx
  exact (hfix x hxP (hK.subset_vertexSet hs.1 hx)).symm ▸ hxP

/-- A fold maps the completion into that of the image. -/
theorem Folds.image_map_mem_coned (h : Folds P K f) (hK : IsFiniteComplex K)
    {s : Finset (Option V)} (hs : s ∈ coned (P : Set V) K) :
    s.image (Option.map f) ∈ coned (P : Set V) (rename f K) :=
  DefectTQFT.image_map_mem_coned (fun _ hx hxK => h.apply_eq_self hx hxK) hK hs

/-- Pushing along a fold gives cycles of the image. -/
theorem Folds.isCycle_push (h : Folds P K f) (hK : IsFiniteComplex K)
    {c : (Fin (n + 1) → Option V) →₀ ℤ} (hc : IsCycle (coned P K) c) :
    IsCycle (coned P (rename f K)) (push (Option.map f) c) :=
  hc.push _ fun _ hs => h.image_map_mem_coned hK hs

/-- An exchange off `P` carries cycles of the completion. -/
theorem carries_coned_exchange [Infinite V] (hK : IsFiniteComplex K) (hn : 1 ≤ n)
    (hlinks : SphereLinks none (n + 1) (coned (P : Set V) K)) {A Q : Finset V}
    (hex : IsExchange K A Q) (hA : ¬A ⊆ P) (hQ : ¬Q ⊆ P) :
    Carries none n (coned (P : Set V) K) (coned P (exchange K A Q)) (A.image some)
      (Q.image some) := by
  obtain ⟨hex', hoA, hoQ, e⟩ := exchange_coned (P := (P : Set V)) hK hex
    (by simpa using hA) (by simpa using hQ)
  rw [e]
  exact carries_exchange (isFiniteComplex_coned hK) hlinks hn
    (by simpa [mem_coned] using hK.empty_mem) hex' hoA hoQ

/-- A cycle pushed along the move of `x` onto `v` agrees with it away from `x` and the edge, when
each simplex at `x` without either end of the edge makes a face with `y`. -/
theorem agree_push_fold {x v y : V} (hK : IsFiniteComplex K) (hn : 1 ≤ n)
    (hlinks : SphereLinks none (n + 1) (coned (P : Set V) K)) (hx : x ∉ P) (hyx : y ≠ x)
    (hins : ∀ s ∈ K, x ∈ s → v ∉ s → y ∉ s → insert y s ∈ K)
    {c : (Fin (n + 1) → Option V) →₀ ℤ} (hc : IsCycle (coned P K) c) :
    Agree (({x} : Finset V).image some) (({y, v} : Finset V).image some) c
      (push (Option.map (update id x v)) c) := by
  intro t hA hQ
  have hzero : ∀ {z : Fin (n + 1) → Option V}, ¬Injective z →
      c z = 0 ∧ push (Option.map (update id x v)) c z = 0 := fun hz =>
    ⟨hc.eq_zero_of_not_injective hz,
      (hc.push _ (K := Set.univ) fun _ _ => trivial).eq_zero_of_not_injective hz⟩
  by_cases hinj : Injective t
  swap
  · rw [(hzero hinj).1, (hzero hinj).2]
  have hxt : some x ∉ univ.image t := by simpa using hA
  have hfix : Option.map (update id x v) ∘ t = t := funext fun i => by
    cases hi : t i with
    | none => simp [hi]
    | some z =>
      have hzx : z ≠ x := fun e => hxt (mem_image.2 ⟨i, mem_univ i, hi.trans (congrArg some e)⟩)
      simp [hi, update_of_ne hzx]
  refine push_apply_eq hfix fun g hg he => ?_
  have hgi := hc.injective_of_mem_support hg
  by_cases hxg : some x ∈ univ.image g
  swap
  · refine funext fun i => ?_
    rw [← he]
    cases hi : g i with
    | none => simp [hi]
    | some z =>
      have hzx : z ≠ x := fun e => hxg (mem_image.2 ⟨i, mem_univ i, hi.trans (congrArg some e)⟩)
      simp [hi, update_of_ne hzx]
  exfalso
  obtain ⟨i, -, hi⟩ := mem_image.1 hxg
  have hvt : some v ∈ univ.image t := mem_image.2 ⟨i, mem_univ i, by simp [← he, hi]⟩
  set s := eraseNone (univ.image g)
  obtain ⟨hsK, hsP⟩ := hc.image_mem g hg
  have hxs : x ∈ s := mem_eraseNone.2 hxg
  have hnone : none ∉ univ.image g := fun h => hx (hsP h hxs)
  have hvs : v ∉ s := fun hv => by
    obtain ⟨j, -, hj⟩ := mem_image.1 (mem_eraseNone.1 hv)
    by_cases hxv : v = x
    · exact hxt (hxv ▸ hvt)
    · have : i = j := hinj <| by
        rw [← he]
        simp [hi, hj, update_of_ne hxv]
      rw [this, hj] at hi
      exact hxv (Option.some_injective V hi)
  have hys : y ∉ s := fun hy => hQ fun o ho => by
    simp only [image_insert, image_singleton, mem_insert, mem_singleton] at ho
    rcases ho with rfl | rfl
    · obtain ⟨j, -, hj⟩ := mem_image.1 (mem_eraseNone.1 hy)
      exact mem_image.2 ⟨j, mem_univ j, by rw [← he]; simp [hj, update_of_ne hyx]⟩
    · exact hvt
  have hcard : s.card = n + 1 := by
    have e : s.image some = univ.image g := by
      rw [image_some_eraseNone, erase_eq_of_notMem hnone]
    rw [← card_image_of_injective s (Option.some_injective V), e, card_image_of_injective _ hgi,
      card_univ, Fintype.card_fin]
  have hle := hlinks.card_le (isFiniteComplex_coned hK) (by omega)
    (t := (insert y s).image some) (image_some_mem_coned.2 (hins s hsK hxs hvs hys))
    (mem_image_of_mem some (mem_insert_self y s)) (by simp)
  rw [card_image_of_injective _ (Option.some_injective V), card_insert_of_notMem hys, hcard] at hle
  omega

variable [Infinite V]

/-- A fold carries each cycle to its push-forward. -/
theorem Folds.carriesPush (h : Folds P K f) (hK : IsFiniteComplex K) (hn : 1 ≤ n)
    (hlinks : SphereLinks none (n + 1) (coned (P : Set V) K)) : CarriesPush P n K f := by
  induction h with
  | @perm K π hπ =>
    obtain ⟨hπo, hfix, e⟩ := rename_coned (P := (P : Set V)) (K := K) π hπ
    obtain ⟨hm, hs⟩ := carriesRename (isFiniteComplex_coned hK) hlinks hn
      (by simpa [mem_coned] using hK.empty_mem) _ hπo hfix
    rw [← e] at hm hs
    have hmap : Option.map π = Equiv.optionCongr π := rfl
    refine ⟨hm, fun c hc => ?_, fun c hc => ⟨push (Equiv.optionCongr π).symm c, ?_, ?_⟩⟩
    · have := hs _ (isTopCycle_coe hc)
      rwa [show ⇑(push (Option.map π) c) = pushCycle (Equiv.optionCongr π) c from ?_]
      funext g
      obtain ⟨g, rfl⟩ : ∃ g', Equiv.optionCongr π ∘ g' = g :=
        ⟨(Equiv.optionCongr π).symm ∘ g, funext fun i => by simp⟩
      rw [hmap, push, Finsupp.mapDomain_apply (Equiv.optionCongr π).injective.comp_left, pushCycle,
        ← comp_assoc, Equiv.symm_comp_self, id_comp]
    · refine hc.push _ fun s hs => ?_
      rw [e] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      rwa [image_image, Equiv.symm_comp_self, image_id]
    · rw [hmap, push_push, Equiv.self_comp_symm, Canon.Stellar.push_id]
  | @fold K x v y hex hx hy he hins =>
    have hA : ¬({x} : Finset V) ⊆ P := fun hs => hx (singleton_subset_iff.1 hs)
    have hQ : ¬({y, v} : Finset V) ⊆ P := fun hs => hy (hs (mem_insert_self _ _))
    have hC := carries_coned_exchange hK hn hlinks hex hA hQ
    rw [he] at hC
    have hnot : ∀ t ∈ coned (P : Set V) (rename (update id x v) K),
        ¬({x} : Finset V).image some ⊆ t := fun t ht hs => by
      rw [← he] at ht
      exact ht.1.1 fun z hz => mem_eraseNone.2 (hs (mem_image_of_mem _ hz))
    have huniq : ∀ {c c₁ : (Fin (n + 1) → Option V) →₀ ℤ}, IsCycle (coned P K) c →
        IsCycle (coned P (rename (update id x v) K)) c₁ →
        Agree (({x} : Finset V).image some) (({y, v} : Finset V).image some) c c₁ →
        push (Option.map (update id x v)) c = c₁ := fun hc h₁ hag => by
      refine Away.eq_of_agree h₁ ((Folds.fold hex hx hy he hins).isCycle_push hK hc)
        (Q := ({y, v} : Finset V).image some) hnot
        ((insert_nonempty y ({v} : Finset V)).image _) fun t h h' => ?_
      rw [agree_push_fold hK hn hlinks hx
        (fun e => disjoint_singleton_left.1 hex.disjoint (e ▸ mem_insert_self _ _)) hins hc t h h', hag t h h']
    refine ⟨hC.moves, fun c hc => ?_, fun c' hc' => ?_⟩
    · obtain ⟨ω, hω, hag, hs⟩ := hC.1 _ (isTopCycle_coe hc)
      rwa [huniq hc hω.isCycle_ofSupportFinite hag]
    · obtain ⟨ω, hω, hag, -⟩ := hC.2 _ (isTopCycle_coe hc')
      exact ⟨_, hω.isCycle_ofSupportFinite, huniq hω.isCycle_ofSupportFinite hc' hag⟩
  | @square K f A Q hex hA hQ h hex' hA' hQ' he ih =>
    have hK₁ := hK.exchange hex.nonempty_left Q
    have hC := carries_coned_exchange hK hn hlinks hex hA hQ
    obtain ⟨hm, hfwd, hbwd⟩ := ih hK₁ (hC.moves.sphereLinks hlinks)
    have hex₁ : IsExchange (rename f (exchange K A Q)) (Q.image f) (A.image f) :=
      he ▸ hex'.symm (hK.rename f)
    have hC' := carries_coned_exchange (hK₁.rename f) hn
      (hm.sphereLinks (hC.moves.sphereLinks hlinks)) hex₁ hQ' hA'
    rw [show exchange (rename f (exchange K A Q)) (Q.image f) (A.image f) = rename f K from
      he ▸ hex'.exchange_exchange (hK.rename f)] at hC'
    have hsq : Folds P K f := .square hex hA hQ h hex' hA' hQ' he
    have hnot : ∀ t ∈ coned (P : Set V) (rename f K), ¬(Q.image f).image some ⊆ t := fun t ht hs =>
      hex'.not_subset (hK.rename f) ht.1 fun z hz => mem_eraseNone.2 (hs (mem_image_of_mem _ hz))
    have huniq : ∀ {c c₁ c₂ : (Fin (n + 1) → Option V) →₀ ℤ}, IsCycle (coned P K) c →
        IsCycle (coned P (rename f K)) c₂ →
        Agree (A.image some) (Q.image some) c c₁ →
        Agree ((Q.image f).image some) ((A.image f).image some) (push (Option.map f) c₁) c₂ →
        push (Option.map f) c = c₂ := fun hc h₂ hag hag' => by
      refine Away.eq_of_agree h₂ (hsq.isCycle_push hK hc) (Q := (A.image f).image some) hnot
        ((hex.nonempty_left.image _).image _) ?_
      have hpush := push_eq_of_agree hag (Option.map f)
      rw [image_image, image_image, show Option.map f ∘ some = some ∘ f from rfl, ← image_image,
        ← image_image] at hpush
      intro t h h'
      exact ((hag' t h h').trans (hpush t h' h)).symm
    refine ⟨hC.moves.trans (hm.trans hC'.moves), fun c hc => ?_, fun c' hc' => ?_⟩
    · obtain ⟨ω, hω, hag, hs⟩ := hC.1 _ (isTopCycle_coe hc)
      obtain ⟨ω', hω', hag', hs'⟩ :=
        hC'.1 _ (isTopCycle_coe (h.isCycle_push hK₁ hω.isCycle_ofSupportFinite))
      refine hs.trans ((hfwd _ hω.isCycle_ofSupportFinite).trans ?_)
      rwa [huniq hc hω'.isCycle_ofSupportFinite hag hag']
    · obtain ⟨ω', hω', hag', -⟩ := hC'.2 _ (isTopCycle_coe hc')
      obtain ⟨c₁, hc₁, e⟩ := hbwd _ hω'.isCycle_ofSupportFinite
      obtain ⟨ω, hω, hag, -⟩ := hC.2 _ (isTopCycle_coe hc₁)
      refine ⟨_, hω.isCycle_ofSupportFinite, huniq hω.isCycle_ofSupportFinite hc' hag ?_⟩
      rw [e]
      exact hag'
  | @trans K f g h h' ih ih' =>
    obtain ⟨hm, hfwd, hbwd⟩ := ih hK hlinks
    obtain ⟨hm', hfwd', hbwd'⟩ := ih' (hK.rename f) (hm.sphereLinks hlinks)
    rw [CarriesPush, ← rename_rename]
    refine ⟨hm.trans hm', fun c hc => ?_, fun c' hc' => ?_⟩
    · have := (hfwd c hc).trans (hfwd' _ (h.isCycle_push hK hc))
      rwa [push_push, Option.map_comp_map] at this
    · obtain ⟨c₁, hc₁, rfl⟩ := hbwd' c' hc'
      obtain ⟨c, hc, rfl⟩ := hbwd c₁ hc₁
      exact ⟨c, hc, by rw [push_push, Option.map_comp_map]⟩
  | @congr K f g h hfg ih =>
    obtain ⟨hm, hfwd, hbwd⟩ := ih hK hlinks
    have e := rename_congr hK hfg
    have epush : ∀ {c : (Fin (n + 1) → Option V) →₀ ℤ}, IsCycle (coned P K) c →
        push (Option.map f) c = push (Option.map g) c := fun hc =>
      push_congr fun s hs => funext fun i => by
        cases hi : s i with
        | none => simp [hi]
        | some z =>
          have : z ∈ eraseNone (univ.image s) :=
            mem_eraseNone.2 (mem_image.2 ⟨i, mem_univ i, hi⟩)
          simp [hi, hfg z (hK.subset_vertexSet (hc.image_mem s hs).1 this)]
    rw [CarriesPush, ← e]
    exact ⟨hm, fun c hc => epush hc ▸ hfwd c hc,
      fun c' hc' => let ⟨c, hc, he⟩ := hbwd c' hc'; ⟨c, hc, epush hc ▸ he⟩⟩

end DefectTQFT
