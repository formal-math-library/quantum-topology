/-
Equivalences of fundamental groupoids and cocycle bases carried along inverse maps of subsets.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.Stack
import Canon.Lemmas.FloerApplications.FibredDetection.CocycleBasis

/-!
# Transfer along inverse maps, and bases of unions

Two subsets with inverse continuous maps have the same equivalences of fundamental groupoids and
the same cocycle bases.  A cocycle basis passes along an equivalence of the carrier, restricts to
a saturated part, and that of an open set relative to its part in an open germ is one of the union
with the germ.

## Main results

* `FarFloer.FibredDetection.IsGroupoidOnto.of_inverse`, `IsGroupoidEquiv.of_inverse`,
  `IsCocycleBasis.of_inverse`
* `FarFloer.FibredDetection.IsCocycleBasis.trans`, `IsCocycleBasis.union`,
  `IsCocycleBasis.inter_saturated`
-/

open Set Topology unitInterval VanKampen

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {A B : Set X}
  {A' B' : Set Y} {f : X → Y} {g : Y → X} {H : Type*} [Group H]

/-- A path of a set carried by a map that is continuous on it. -/
private def mapOn (hf : ContinuousOn f B) {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ B) :
    Path (f a) (f b) :=
  p.map' (hf.mono (range_subset_iff.2 hp))

/-- Homotopies in a set are carried by a map that is continuous on it. -/
private theorem homotopicIn_mapOn (hf : ContinuousOn f B) (hm : MapsTo f B B') {a b : X}
    {p q : Path a b} (h : p.HomotopicIn B q) :
    (mapOn hf p h.mem_left).HomotopicIn B' (mapOn hf q h.mem_right) := by
  obtain ⟨F, hF⟩ := h.exists_homotopy
  exact Path.HomotopicIn.of_homotopy
    { toFun := fun z => f (F z)
      continuous_toFun := hf.comp_continuous F.continuous hF
      map_zero_left := fun t => congrArg f (F.apply_zero t)
      map_one_left := fun t => congrArg f (F.apply_one t)
      prop' := fun t z hz => congrArg f (F.eq_fst t hz) } fun z => hm (hF z)

/-- A cocycle is pulled back along a map that is continuous on a set. -/
theorem exists_isCocycleOn_mapOn (hf : ContinuousOn f B) (hm : MapsTo f B B')
    {Φ : ∀ a b : Y, Path a b → H} (hΦ : IsCocycleOn B' Φ) :
    ∃ Ψ : ∀ a b : X, Path a b → H, IsCocycleOn B Ψ ∧
      ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ B),
        Ψ _ _ p = Φ _ _ (p.map' (hf.mono (range_subset_iff.2 hp))) := by
  classical
  let Ψ : ∀ a b : X, Path a b → H := fun _ _ p =>
    if hp : ∀ t, p t ∈ B then Φ _ _ (mapOn hf p hp) else 1
  have hΨ : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ B), Ψ _ _ p = Φ _ _ (mapOn hf p hp) :=
    fun p hp => dif_pos hp
  refine ⟨Ψ, ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩, hΨ⟩
  · rw [hΨ _ (Path.trans_mem hp hq), hΨ p hp, hΨ q hq,
      ← hΦ.1 _ _ (fun t => hm (hp t)) (fun t => hm (hq t))]
    congr 1
    ext t
    show f ((p.trans q) t) = ((mapOn hf p hp).trans (mapOn hf q hq)) t
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  · rw [hΨ p hp, hΨ q hq]
    exact (homotopicIn_mapOn hf hm ⟨hp, hq, hpq⟩).cocycle_eq hΦ

/-- An inclusion that is onto corresponds to one under inverse maps of the larger sets. -/
theorem IsGroupoidOnto.of_inverse (h : IsGroupoidOnto A B) (hf : ContinuousOn f B)
    (hfm : MapsTo f B B') (hg : ContinuousOn g B') (hgm : MapsTo g B' B)
    (hfg : ∀ y ∈ B', f (g y) = y) (hA' : A' ⊆ B') (hfA : MapsTo f A A') (hgA : MapsTo g A' A) :
    IsGroupoidOnto A' B' where
  subset := hA'
  joined y hy := by
    obtain ⟨a, ha, η, hη⟩ := h.joined _ (hgm hy)
    exact ⟨f a, hfA ha, (mapOn hf η hη).cast (hfg y hy).symm rfl, fun t => hfm (hη t)⟩
  onto {a a'} ha ha' p hp := by
    obtain ⟨q, hq, hpq⟩ := h.onto (hgA ha) (hgA ha') (mapOn hg p hp) fun t => hgm (hp t)
    have hqB := fun t => h.subset (hq t)
    let q' : Path a a' := (mapOn hf q hqB).cast (hfg a (hA' ha)).symm (hfg a' (hA' ha')).symm
    refine ⟨q', fun t => hfA (hq t), ?_⟩
    obtain ⟨F, hF⟩ := (homotopicIn_mapOn hf hfm hpq).exists_homotopy
    exact Path.HomotopicIn.of_homotopy
      { toFun := F
        continuous_toFun := F.continuous
        map_zero_left := fun t => (F.apply_zero t).trans (hfg _ (hp t))
        map_one_left := fun t => F.apply_one t
        prop' := fun t z hz => (F.eq_fst t hz).trans (hfg _ (hp z)) } hF

/-- An equivalence corresponds to one under inverse maps of the larger sets. -/
theorem IsGroupoidEquiv.of_inverse (h : IsGroupoidEquiv A B) (hf : ContinuousOn f B)
    (hfm : MapsTo f B B') (hg : ContinuousOn g B') (hgm : MapsTo g B' B)
    (hfg : ∀ y ∈ B', f (g y) = y) (hA' : A' ⊆ B') (hfA : MapsTo f A A') (hgA : MapsTo g A' A) :
    IsGroupoidEquiv A' B' :=
  { h.toIsGroupoidOnto.of_inverse hf hfm hg hgm hfg hA' hfA hgA with
    extends' := fun {G} _ {Φ} hΦ => by
      obtain ⟨Θ, hΘ, hΘe⟩ := exists_isCocycleOn_mapOn (hf.mono h.subset) hfA hΦ
      obtain ⟨Ψ, hΨ, hΨe⟩ := h.extends' hΘ
      obtain ⟨Λ, hΛ, hΛe⟩ := exists_isCocycleOn_mapOn hg hgm hΨ
      refine ⟨Λ, hΛ, fun {a b} p hp => ?_⟩
      rw [hΛe p fun t => hA' (hp t), hΨe _ fun t => hgA (hp t), hΘe _ fun t => hgA (hp t)]
      exact congr_of_forall_eq Φ _ _ fun t => hfg _ (hA' (hp t)) }

variable {S S' U : Set X} {ι : Type*} {a b : ι → X} {e : ∀ i, Path (a i) (b i)}

/-- Cocycles that agree on the paths in `S` with ends in `A` agree on all paths in `S` after a
gauge that is trivial on `A`, if every point of `S` is joined in `S` to `A`. -/
theorem exists_gauge_of_eq (hj : ∀ x ∈ S, ∃ y ∈ A, JoinedIn S x y) {Φ Ψ : ∀ a b : X, Path a b → H}
    (hΦ : IsCocycleOn S Φ) (hΨ : IsCocycleOn S Ψ)
    (he : ∀ {x y : X}, x ∈ A → y ∈ A → ∀ p : Path x y, (∀ t, p t ∈ S) → Φ _ _ p = Ψ _ _ p) :
    ∃ u : X → H, (∀ x ∈ A, u x = 1) ∧ (∀ x ∉ S, u x = 1) ∧
      ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ S) → (u x)⁻¹ * Φ _ _ p * u y = Ψ _ _ p := by
  classical
  have hj' : ∀ x ∈ S, ∃ r ∈ A, ∃ η : Path x r, ∀ t, η t ∈ S := fun x hx => by
    obtain ⟨r, hr, h⟩ := hj x hx
    exact ⟨r, hr, h.somePath, h.somePath_mem⟩
  choose r hr η hη using hj'
  let u : X → H := fun x =>
    if x ∈ A then 1 else if hx : x ∈ S then Φ _ _ (η x hx) * (Ψ _ _ (η x hx))⁻¹ else 1
  have hu : ∀ x (hx : x ∈ S), u x = Φ _ _ (η x hx) * (Ψ _ _ (η x hx))⁻¹ := fun x hx => by
    by_cases hxA : x ∈ A
    · rw [show u x = 1 from if_pos hxA, he hxA (hr x hx) _ (hη x hx), mul_inv_cancel]
    · simp only [u, if_neg hxA, dif_pos hx]
  refine ⟨u, fun x hx => if_pos hx, fun x hx => ?_, fun {x y} p hp => ?_⟩
  · by_cases hxA : x ∈ A
    exacts [if_pos hxA, by simp [u, hxA, hx]]
  have hx : x ∈ S := by simpa using hp 0
  have hy : y ∈ S := by simpa using hp 1
  have key := he (hr x hx) (hr y hy) _
    (Path.trans_mem (Path.symm_mem (hη x hx)) (Path.trans_mem hp (hη y hy)))
  rw [hΦ.1 _ _ (Path.symm_mem (hη x hx)) (Path.trans_mem hp (hη y hy)), hΦ.1 _ _ hp (hη y hy),
    hΦ.symm _ (hη x hx), hΨ.1 _ _ (Path.symm_mem (hη x hx)) (Path.trans_mem hp (hη y hy)),
    hΨ.1 _ _ hp (hη y hy), hΨ.symm _ (hη x hx)] at key
  rw [hu x hx, hu y hy]
  calc _ = Ψ _ _ (η x hx) * ((Φ _ _ (η x hx))⁻¹ * (Φ _ _ p * Φ _ _ (η y hy))) *
        (Ψ _ _ (η y hy))⁻¹ := by group
    _ = _ := by rw [key]; group

/-- A cocycle basis passes along an equivalence of the carrier. -/
theorem IsCocycleBasis.trans (he : IsCocycleBasis S A e) (h : IsGroupoidEquiv S S') (hA : A ⊆ S) :
    IsCocycleBasis S' A e where
  mem i t := h.subset (he.mem i t)
  ends := he.ends
  joined x hx := by
    obtain ⟨y, hy, η, hη⟩ := h.joined x hx
    obtain ⟨z, hz, hyz⟩ := he.joined y hy
    exact ⟨z, hz, (JoinedIn.trans ⟨η, hη⟩ (hyz.mono h.subset))⟩
  exists_extension {G} _ Φ hΦ g := by
    obtain ⟨Ψ, hΨ, hΨA, hΨe⟩ := he.exists_extension Φ hΦ g
    obtain ⟨Θ, hΘ, hΘS⟩ := h.extends' hΨ
    exact ⟨Θ, hΘ, fun p hp => (hΘS p fun t => hA (hp t)).trans (hΨA p hp),
      fun i => (hΘS _ (he.mem i)).trans (hΨe i)⟩
  eq_of_eq {G} _ Ψ Ψ' hΨ hΨ' hA' hi {x y} p hp hx hy := by
    obtain ⟨q, hq, hpq⟩ := h.onto (hA hx) (hA hy) p hp
    rw [hpq.cocycle_eq hΨ, hpq.cocycle_eq hΨ']
    exact he.eq_of_eq Ψ Ψ' (hΨ.mono h.subset) (hΨ'.mono h.subset) hA' hi q hq hx hy

/-- **Bases of unions.**  A basis of an open set relative to its part in an open germ is one of
the union with the germ. -/
theorem IsCocycleBasis.union (he : IsCocycleBasis S (S ∩ U) e) (hS : IsOpen S) (hU : IsOpen U) :
    IsCocycleBasis (S ∪ U) U e where
  mem i t := .inl (he.mem i t)
  ends i := ⟨(he.ends i).1.2, (he.ends i).2.2⟩
  joined x hx := by
    rcases hx with hx | hx
    · obtain ⟨y, hy, hxy⟩ := he.joined x hx
      exact ⟨y, hy.2, hxy.mono subset_union_left⟩
    · exact ⟨x, hx, JoinedIn.refl (.inr hx)⟩
  exists_extension {G} _ Φ hΦ g := by
    obtain ⟨Ψ, hΨ, hΨA, hΨe⟩ := he.exists_extension Φ (hΦ.mono inter_subset_right) g
    obtain ⟨Θ, hΘ, hΘS, hΘU⟩ := exists_isCocycleOn_union_of_eq hS hU hΨ hΦ
      fun p hpS hpU => hΨA p fun t => ⟨hpS t, hpU t⟩
    exact ⟨Θ, hΘ, hΘU, fun i => (hΘS _ (he.mem i)).trans (hΨe i)⟩
  eq_of_eq {G} _ Ψ Ψ' hΨ hΨ' hA hi {x y} p hp hx hy := by
    obtain ⟨u, hu1, hu2, hu⟩ := exists_gauge_of_eq he.joined (hΨ.mono subset_union_left)
      (hΨ'.mono subset_union_left) fun {a b} ha hb q hq =>
        he.eq_of_eq Ψ Ψ' (hΨ.mono subset_union_left) (hΨ'.mono subset_union_left)
          (fun r hr => hA r fun t => (hr t).2) hi q hq ha hb
    have hone : ∀ z ∈ U, u z = 1 := fun z hz => by
      by_cases hzS : z ∈ S
      exacts [hu1 z ⟨hzS, hz⟩, hu2 z hzS]
    have h := IsCocycleOn.eq_of_forall_mem (U := S ∪ U) (W := fun j : Bool => bif j then S else U)
      (fun j => by cases j <;> assumption) (hΨ.gauge u) hΨ'
      (fun z hz => hz.elim (fun h => mem_iUnion.2 ⟨true, h⟩) fun h => mem_iUnion.2 ⟨false, h⟩)
      (fun j c d q _ hq => by
        cases j
        · show (u c)⁻¹ * Ψ _ _ q * u d = Ψ' _ _ q
          rw [hone c (by simpa using hq 0), hone d (by simpa using hq 1), inv_one, one_mul,
            mul_one, hA q hq]
        · exact hu q hq) p hp
    beta_reduce at h
    rwa [hone x hx, hone y hy, inv_one, one_mul, mul_one] at h

/-- A cocycle basis restricts to a part that the paths of the carrier do not leave. -/
theorem IsCocycleBasis.inter_saturated (he : IsCocycleBasis S A e) (hAS : A ⊆ S) {W : Set X}
    (hW : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ S) → x ∈ W → ∀ t, p t ∈ W) :
    IsCocycleBasis (S ∩ W) (A ∩ W) fun i : {i // a i ∈ W} => e i where
  mem i t := ⟨he.mem i t, hW _ (he.mem i) i.2 t⟩
  ends i := ⟨⟨(he.ends i).1, i.2⟩, (he.ends i).2, by simpa using hW _ (he.mem i) i.2 1⟩
  joined x hx := by
    obtain ⟨y, hy, h⟩ := he.joined x hx.1
    exact ⟨y, ⟨hy, by simpa using hW _ h.somePath_mem hx.2 1⟩, h.somePath,
      fun t => ⟨h.somePath_mem t, hW _ h.somePath_mem hx.2 t⟩⟩
  exists_extension {G} _ Φ hΦ g := by
    classical
    let Φ' : ∀ x y : X, Path x y → G := fun x _ q => if x ∈ W then Φ _ _ q else 1
    have hΦ' : IsCocycleOn A Φ' := by
      have hin : ∀ {x y : X} (q : Path x y), (∀ t, q t ∈ A) → x ∈ W → ∀ t, q t ∈ A ∩ W :=
        fun q hq hx t => ⟨hq t, hW q (fun s => hAS (hq s)) hx t⟩
      refine ⟨fun {x y z} q r hq hr => ?_, fun {x y} q r hq hr hqr => ?_⟩
      · by_cases hx : x ∈ W
        · have hy : y ∈ W := by simpa using (hin q hq hx 1).2
          simp only [Φ', if_pos hx, if_pos hy]
          exact hΦ.1 q r (hin q hq hx) (hin r hr hy)
        · have hy : y ∉ W := fun hy => hx <| by
            simpa using (hin q.symm (Path.symm_mem hq) hy 1).2
          simp [Φ', hx, hy]
      · by_cases hx : x ∈ W
        · simp only [Φ', if_pos hx]
          obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy (⟨hq, hr, hqr⟩ : q.HomotopicIn A r)
          have hFW : ∀ z, F z ∈ W := fun z =>
            hW (F.evalAt z.2) (fun v => hAS (hF (v, z.2))) (hin q hq hx z.2).2 z.1
          exact (Path.HomotopicIn.of_homotopy (S := A ∩ W) F
            fun z => ⟨hF z, hFW z⟩).cocycle_eq hΦ
        · simp [Φ', hx]
    obtain ⟨Ψ, hΨ, hΨA, hΨe⟩ := he.exists_extension Φ' hΦ'
      fun i => if h : a i ∈ W then g ⟨i, h⟩ else 1
    refine ⟨Ψ, hΨ.mono inter_subset_left, fun q hq => ?_, fun i => ?_⟩
    · rw [hΨA q fun t => (hq t).1]
      exact if_pos (by simpa using (hq 0).2)
    · rw [hΨe i, dif_pos i.2]
  eq_of_eq {G} _ Ψ Ψ' hΨ hΨ' hA hi {x y} p hp hx hy := by
    classical
    have hext : ∀ {Θ : ∀ x y : X, Path x y → G}, IsCocycleOn (S ∩ W) Θ →
        IsCocycleOn S fun x y q => if x ∈ W then Θ x y q else 1 := by
      intro Θ hΘ
      have hin : ∀ {x y : X} (q : Path x y), (∀ t, q t ∈ S) → x ∈ W → ∀ t, q t ∈ S ∩ W :=
        fun q hq hx t => ⟨hq t, hW q hq hx t⟩
      refine ⟨fun {x y z} q r hq hr => ?_, fun {x y} q r hq hr hqr => ?_⟩
      · by_cases hx : x ∈ W
        · have hy : y ∈ W := by simpa using (hin q hq hx 1).2
          simp only [if_pos hx, if_pos hy]
          exact hΘ.1 q r (hin q hq hx) (hin r hr hy)
        · have hy : y ∉ W := fun hy => hx <| by
            simpa using (hin q.symm (Path.symm_mem hq) hy 1).2
          simp [hx, hy]
      · by_cases hx : x ∈ W
        · simp only [if_pos hx]
          obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy (⟨hq, hr, hqr⟩ : q.HomotopicIn S r)
          exact (Path.HomotopicIn.of_homotopy (S := S ∩ W) F fun z =>
            ⟨hF z, hW (F.evalAt z.2) (fun v => hF (v, z.2))
              (hW q hq hx z.2) z.1⟩).cocycle_eq hΘ
        · simp [hx]
    have h := he.eq_of_eq _ _ (hext hΨ) (hext hΨ')
      (fun {c d} q hq => by
        by_cases hc : c ∈ W
        · simp only [if_pos hc]
          exact hA q fun t => ⟨hq t, hW q (fun s => hAS (hq s)) hc t⟩
        · simp [hc])
      (fun i => by
        by_cases hc : a i ∈ W
        · simp only [if_pos hc]
          exact hi ⟨i, hc⟩
        · simp [hc]) p (fun t => (hp t).1) hx.1 hy.1
    simpa [hx.2] using h

variable {S₁ : Set Y}

/-- A cocycle basis is carried by inverse maps of the carriers. -/
theorem IsCocycleBasis.of_inverse (he : IsCocycleBasis S A e) (hAS : A ⊆ S)
    (hf : ContinuousOn f S) (hfm : MapsTo f S S₁) (hg : ContinuousOn g S₁) (hgm : MapsTo g S₁ S)
    (hfg : ∀ y ∈ S₁, f (g y) = y) (hgf : ∀ x ∈ S, g (f x) = x) (hA' : A' ⊆ S₁)
    (hfA : MapsTo f A A') (hgA : MapsTo g A' A) :
    ∃ e' : ∀ i, Path (f (a i)) (f (b i)), IsCocycleBasis S₁ A' e' := by
  refine ⟨fun i => mapOn hf (e i) (he.mem i), ⟨fun i t => hfm (he.mem i t),
    fun i => ⟨hfA (he.ends i).1, hfA (he.ends i).2⟩, fun y hy => ?_, ?_, ?_⟩⟩
  · obtain ⟨x, hx, h⟩ := he.joined _ (hgm hy)
    exact ⟨f x, hfA hx, (mapOn hf h.somePath h.somePath_mem).cast (hfg y hy).symm rfl,
      fun t => hfm (h.somePath_mem t)⟩
  · intro G _ Φ hΦ v
    obtain ⟨Θ, hΘ, hΘe⟩ := exists_isCocycleOn_mapOn (hf.mono hAS) hfA hΦ
    obtain ⟨Ψ, hΨ, hΨA, hΨe⟩ := he.exists_extension Θ hΘ v
    obtain ⟨Λ, hΛ, hΛe⟩ := exists_isCocycleOn_mapOn hg hgm hΨ
    refine ⟨Λ, hΛ, fun {x y} q hq => ?_, fun i => ?_⟩
    · rw [hΛe q fun t => hA' (hq t), hΨA _ fun t => hgA (hq t), hΘe _ fun t => hgA (hq t)]
      exact congr_of_forall_eq Φ _ _ fun t => hfg _ (hA' (hq t))
    · rw [hΛe _ fun t => hfm (he.mem i t)]
      exact (congr_of_forall_eq Ψ _ _ fun t => hgf _ (he.mem i t)).trans (hΨe i)
  · intro G _ Ψ Ψ' hΨ hΨ' hA hi x y q hq hx hy
    obtain ⟨Θ, hΘ, hΘe⟩ := exists_isCocycleOn_mapOn hf hfm hΨ
    obtain ⟨Θ', hΘ', hΘe'⟩ := exists_isCocycleOn_mapOn hf hfm hΨ'
    have h := he.eq_of_eq Θ Θ' hΘ hΘ'
      (fun r hr => by
        rw [hΘe r fun t => hAS (hr t), hΘe' r fun t => hAS (hr t)]
        exact hA _ fun t => hfA (hr t))
      (fun i => by
        rw [hΘe _ (he.mem i), hΘe' _ (he.mem i)]
        exact hi i)
      (mapOn hg q hq) (fun t => hgm (hq t)) (hgA hx) (hgA hy)
    rw [hΘe _ fun t => hgm (hq t), hΘe' _ fun t => hgm (hq t)] at h
    exact (congr_of_forall_eq Ψ _ _ fun t => (hfg _ (hq t)).symm).trans
      (h.trans (congr_of_forall_eq Ψ' _ _ fun t => hfg _ (hq t)))

end FarFloer.FibredDetection
