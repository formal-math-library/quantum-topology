/-
The labelled sums along starrings and along oriented bistellar steps.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Move
import Canon.Bridge.Proofs.DouglasReutter.Pachner.Preserve

/-!
# Oriented bistellar steps keep the sums

An oriented complex is read on signed 4-simplices and isolated points in `ℕ` along an injective
numbering of its vertices.  If all complete choices give one value along one numbering, they give
it along every numbering, and an oriented bistellar step, being a signed move after renaming,
hands it on.

* `DouglasReutter.Locality.complexSum_starFacets`: starring an edge.
* `DouglasReutter.Locality.signedMove_of_isCoherent`: coherent signs before and after a move.
* `DouglasReutter.Locality.IsReading`: readings of an oriented complex.
* `DouglasReutter.Locality.HasValue`: the common value of the complete choices.
* `DouglasReutter.Locality.HasValue.of_step`, `DouglasReutter.Locality.HasValue.of_reflTransGen`:
  oriented bistellar steps keep it.
-/

open Canon Canon.Pachner DouglasReutter.SingularPachner Function AbstractSimplicialComplex

namespace DouglasReutter.Locality

section Facets

variable {V : Type*} [LinearOrder V] {F F' : Finset (Finset V)} {S S' : Finset V}

omit [LinearOrder V] in
/-- The complex of 4-simplices and points apart from them determines both. -/
theorem withPoints_inj (hF : ∀ f ∈ F, f.card = 5) (hF' : ∀ f ∈ F', f.card = 5)
    (hS : ∀ z ∈ S, ∀ f ∈ F, z ∉ f) (hS' : ∀ z ∈ S', ∀ f ∈ F', z ∉ f)
    (h : withPoints F S = withPoints F' S') : F = F' ∧ S = S' := by
  have facets : ∀ {G G' : Finset (Finset V)} {T T' : Finset V}, (∀ f ∈ G, f.card = 5) →
      (∀ f ∈ G', f.card = 5) → withPoints G T = withPoints G' T' → G ⊆ G' := by
    intro G G' T T' hG hG' e f hf
    have hm : f ∈ withPoints G' T' := e ▸ Or.inl (mem_complexOf hf)
    obtain ⟨f', hf', hsub⟩ :=
      (mem_withPoints_iff_of_two_le (by rw [hG f hf]; norm_num)).1 hm
    rwa [Finset.eq_of_subset_of_card_le hsub (by rw [hG f hf, hG' f' hf'])]
  obtain rfl : F = F' := (facets hF hF' h).antisymm (facets hF' hF h.symm)
  have points : ∀ {T T' : Finset V}, (∀ z ∈ T, ∀ f ∈ F, z ∉ f) →
      withPoints F T = withPoints F T' → T ⊆ T' := by
    intro T T' hT e z hz
    have hm : {z} ∈ withPoints F T' := e ▸ Or.inr ⟨z, hz, rfl⟩
    rcases hm with (h0 | ⟨f, hf, hzf⟩) | ⟨y, hy, hyz⟩
    · exact absurd h0 (Finset.singleton_ne_empty z)
    · exact absurd (Finset.singleton_subset_iff.1 hzf) (hT z hz f hf)
    · exact Finset.singleton_injective hyz ▸ hy
  exact ⟨rfl, (points hS h).antisymm (points hS' h.symm)⟩

/-- An admissible exchange at two or more vertices of the faces of 4-simplices and points is a
move of the 4-simplices, and the points stay apart. -/
theorem canMove_of_exchange {A Q : Finset V} (hF : ∀ f ∈ F, f.card = 5)
    (hS : ∀ z ∈ S, ∀ f ∈ F, z ∉ f) (hex : _root_.Pachner.IsExchange (withPoints F S) A Q)
    (hadm : _root_.Pachner.IsAdmissible (some 5) (withPoints F S) A Q)
    (hfin : _root_.Pachner.IsFiniteComplex (withPoints F S)) (hA : 2 ≤ A.card) :
    CanMove F A Q ∧ ∀ z ∈ S, ∀ f ∈ Bistellar.flip F A Q, z ∉ f := by
  have h6 : (A ∪ Q).card = 6 := by
    rw [Finset.card_union_of_disjoint hex.disjoint, (hadm 5 rfl).1]
  have hQ : ∀ t, Q ⊆ t → t ∉ withPoints F S := fun t ht hm => hex.not_subset hfin hm ht
  have hmem : ∀ b ∈ Q, (A ∪ Q).erase b ∈ F := fun b hb => by
    have hAb : b ∉ A := Finset.disjoint_right.1 hex.disjoint hb
    have hm : A ∪ Q.erase b ∈ withPoints F S :=
      hex.union_mem' (Finset.erase_ssubset hb).not_subset (by
        rw [Finset.sdiff_eq_empty_iff_subset.2 (Finset.erase_subset b Q), Finset.union_empty]
        exact hex.mem)
    have he : (A ∪ Q).erase b = A ∪ Q.erase b := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hAb]
    obtain ⟨f, hf, hsub⟩ := (mem_withPoints_iff_of_two_le
      (hA.trans (Finset.card_le_card Finset.subset_union_left))).1 hm
    rw [← he] at hsub
    rwa [Finset.eq_of_subset_of_card_le hsub (by
      rw [hF f hf, Finset.card_erase_of_mem (Finset.mem_union_right _ hb), h6])]
  refine ⟨⟨hex.disjoint, h6, hex.nonempty_right, hmem,
    fun f hf hQf => hQ f hQf (Or.inl (mem_complexOf hf))⟩, fun z hz f hf hzf => ?_⟩
  rcases Bistellar.mem_flip.1 hf with ⟨hfF, -⟩ | hfN
  · exact hS z hz f hfF hzf
  obtain ⟨a, -, rfl⟩ := Bistellar.mem_omitting.1 hfN
  have hzU : z ∈ A ∪ Q := Finset.union_comm Q A ▸ Finset.mem_of_mem_erase hzf
  by_cases hb : ∃ b ∈ Q, b ≠ z
  · obtain ⟨b, hb, hbz⟩ := hb
    exact hS z hz _ (hmem b hb) (Finset.mem_erase.2 ⟨hbz.symm, hzU⟩)
  · push Not at hb
    exact hQ {z} (fun q hq => Finset.mem_singleton.2 (hb q hq)) (Or.inr ⟨z, hz, rfl⟩)

/-- The two parities at the common tetrahedron of two faces of a simplex. -/
theorem neg_one_pow_position_erase {U : Finset V} {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) :
    (-1 : ℤˣ) ^ position (U.erase x) y * (-1) ^ position (U.erase y) x =
      -((-1) ^ position U x * (-1) ^ position U y) := by
  have e₁ := position_erase_add (a := y) hx
  have e₂ := position_erase_add (a := x) hy
  rw [← e₁, ← e₂]
  rcases hxy.lt_or_gt with hlt | hlt <;> simp [hlt, hlt.not_gt, pow_succ, mul_comm]

/-- **Coherent signs before and after a move, equal where both are defined, form a signed
move.** -/
theorem signedMove_of_isCoherent {A B : Finset V} {σ σ' : Finset V → ℤˣ} (hF : IsPseudoFacets F)
    (h : CanMove F A B) (hA : 2 ≤ A.card) (hσ : IsCoherent F σ)
    (hσ' : IsCoherent (Bistellar.flip F A B) σ')
    (hsame : ∀ f ∈ F, f ∈ Bistellar.flip F A B → σ' f = σ f) :
    SignedMove (F, σ) (Bistellar.flip F A B, σ') := by
  set U := A ∪ B with hU
  obtain ⟨b₀, hb₀⟩ := h.nonempty
  have memU : ∀ b ∈ B, b ∈ U := fun b hb => Finset.mem_union_right _ hb
  have keep : ∀ f ∈ F, f ∉ Bistellar.omitting A B → f ∈ Bistellar.flip F A B := fun f hf ho =>
    Bistellar.mem_flip.2 (Or.inl ⟨hf, ho⟩)
  have ins : ∀ {x y : V}, y ∈ U → x ≠ y → insert y ((U.erase x).erase y) = U.erase x :=
    fun hy hxy => Finset.insert_erase (Finset.mem_erase.2 ⟨hxy.symm, hy⟩)
  have notMem : ∀ {x y : V}, y ∉ (U.erase x).erase y := fun {x y} => Finset.notMem_erase y _
  set c := σ (U.erase b₀) * (-1) ^ position U b₀ with hc
  refine ⟨A, B, h, hA, rfl, fun f hf ho => hsame f hf (keep f hf ho), c, fun b hb => ?_,
    fun a ha => ?_⟩
  · -- two removed 4-simplices share a tetrahedron
    by_cases hbb : b = b₀
    · subst hbb
      rw [hc, mul_assoc, Int.units_mul_self, mul_one]
    have he := hσ ((U.erase b).erase b₀) b₀ b notMem
      (fun hm => Finset.notMem_erase b U (Finset.mem_of_mem_erase hm)) (Ne.symm hbb)
      (by rw [ins (memU b₀ hb₀) hbb]; exact h.mem b hb)
      (by rw [Finset.erase_right_comm, ins (memU b hb) (Ne.symm hbb)]; exact h.mem b₀ hb₀)
    rw [ins (memU b₀ hb₀) hbb, Finset.erase_right_comm, ins (memU b hb) (Ne.symm hbb), faceSign,
      faceSign] at he
    have hp := neg_one_pow_position_erase (memU b hb) (memU b₀ hb₀) hbb
    rw [hc]
    exact (by decide : ∀ s t p q u v : ℤˣ, s * p = -(t * q) → p * q = -(u * v) →
      s = t * v * u) _ _ _ _ _ _ he hp
  · -- a new 4-simplex and a removed one meet a 4-simplex that stays
    have haU : a ∈ U := Finset.mem_union_left _ ha
    have hab : b₀ ≠ a := fun e => Finset.disjoint_left.1 h.disjoint ha (e ▸ hb₀)
    set τ := (U.erase b₀).erase a with hτ
    have hτc : τ.card = 4 := by
      rw [hτ, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, haU⟩),
        Finset.card_erase_of_mem (memU b₀ hb₀), h.card_eq]
    have hold : U.erase b₀ ∈ F := h.mem b₀ hb₀
    obtain ⟨g, hg, hgne⟩ := Finset.exists_mem_ne (by
      rw [hF.tetrahedron τ hτc _ hold (Finset.erase_subset _ _)]
      norm_num : 1 < (F.filter fun g => τ ⊆ g).card) (U.erase b₀)
    obtain ⟨hgF, hτg⟩ := Finset.mem_filter.1 hg
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1
      (show (g \ τ).card = 1 by rw [Finset.card_sdiff_of_subset hτg, hF.card_eq g hgF, hτc])
    have hzτ : z ∉ τ := (Finset.mem_sdiff.1 (hz ▸ Finset.mem_singleton_self z)).2
    have hgz : insert z τ = g := by
      rw [Finset.insert_eq, ← hz, Finset.sdiff_union_of_subset hτg]
    have hgo : g ∉ Bistellar.omitting A B := fun ho => by
      obtain ⟨b, hb, rfl⟩ := Bistellar.mem_omitting.1 ho
      refine hgne (congrArg (Finset.erase (A ∪ B)) ?_)
      by_contra hne
      exact Finset.notMem_erase b (A ∪ B) (hτg (Finset.mem_erase.2
        ⟨fun e => Finset.disjoint_left.1 h.disjoint ha (e ▸ hb), Finset.mem_erase.2
          ⟨hne, memU b hb⟩⟩))
    have hnew : U.erase a ∈ Bistellar.flip F A B :=
      Bistellar.mem_flip.2 (Or.inr (Bistellar.mem_omitting.2 ⟨a, ha, by rw [Finset.union_comm]⟩))
    have hza : z ≠ a := fun e => hgne (by rw [← hgz, e, hτ, ins haU hab])
    have hzb : z ≠ b₀ := fun e => h.erase_notMem ha (by
      rw [← hU, ← ins (memU b₀ hb₀) hab.symm, Finset.erase_right_comm, ← hτ, ← e, hgz]
      exact hgF)
    have hb₀τ : b₀ ∉ τ := fun hm => Finset.notMem_erase b₀ U (Finset.mem_of_mem_erase hm)
    have e₁ := hσ τ a z notMem hzτ hza.symm (by rw [hτ, ins haU hab]; exact hold)
      (hgz ▸ hgF)
    have e₂ := hσ' τ b₀ z hb₀τ hzτ hzb.symm
      (by rw [hτ, Finset.erase_right_comm, ins (memU b₀ hb₀) hab.symm]; exact hnew)
      (hgz ▸ keep g hgF hgo)
    rw [hτ, ins haU hab, ← hτ, hgz, faceSign, faceSign] at e₁
    rw [hτ, Finset.erase_right_comm, ins (memU b₀ hb₀) hab.symm, ← Finset.erase_right_comm, ← hτ,
      hgz, faceSign, faceSign, hsame g hgF (keep g hgF hgo)] at e₂
    have hp := neg_one_pow_position_erase (memU b₀ hb₀) haU hab
    rw [hc]
    exact (by decide : ∀ s t p q r u v : ℤˣ, t * p = r → s * q = r → p * q = -(u * v) →
      s = -(t * u * v)) _ _ _ _ _ _ _ e₁ e₂ hp

/-- A renamed tuple. -/
theorem tupleSign_comp_left {W : Type*} [LinearOrder W] {n : ℕ} {t : Fin n → V}
    (ht : Injective t) {g : V → W} (hg : Injective g) :
    tupleSign (g ∘ t) = permSign g (Finset.univ.image t) * tupleSign t := by
  have hc : (Finset.univ.image t).card = n := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
  set e := (Finset.univ.image t).orderEmbOfFin hc
  obtain ⟨p, hp⟩ := exists_comp_eq ht (g := ⇑e) (by rw [Finset.image_orderEmbOfFin_univ])
  have h1 : tupleSign t = Equiv.Perm.sign p := by
    rw [← congrArg tupleSign hp, tupleSign_comp e.injective,
      tupleSign_of_strictMono e.strictMono, mul_one]
  rw [permSign_eq g hc, h1, ← congrArg (fun r => tupleSign (g ∘ r)) hp, ← comp_assoc,
    tupleSign_comp (hg.comp e.injective), mul_comm]

end Facets

/-- A reading of an oriented complex along a numbering `g` of its vertices: good signed 4-simplices
and points apart from them with the faces and the chain of the complex. -/
structure IsReading (x : OrientedComplex) (g : Fin x.1 → ℕ) (F : Finset (Finset ℕ))
    (S : Finset ℕ) (σ : Finset ℕ → ℤˣ) : Prop where
  /-- The numbering is injective. -/
  injective : Injective g
  /-- The 4-simplices are good. -/
  good : IsGoodFacets F
  /-- The points lie in no 4-simplex. -/
  apart : ∀ z ∈ S, ∀ f ∈ F, z ∉ f
  /-- The signs are coherent. -/
  coherent : IsCoherent F σ
  /-- The faces are those of the complex. -/
  faces : withPoints F S = Finset.image g '' Stellar.baseFaces x.2.1
  /-- The signs are those of the orientation. -/
  chain : IsSignChain F σ (Stellar.push g (Stellar.topChain x.2.2))

/-- Complexes with spherical links of the vertex links have readings along every numbering. -/
theorem exists_isReading {x : OrientedComplex} (hx : HasSphereVertexLinks x) {g : Fin x.1 → ℕ}
    (hg : Injective g) : ∃ F S σ, IsReading x g F S σ := by
  classical
  obtain ⟨π, hπ⟩ := _root_.Pachner.exists_perm_eqOn (S := (Finset.univ : Finset (Fin x.1)))
    (f := Fin.val) (g := g) Fin.val_injective.injOn hg.injOn
  have hπ' : ⇑π ∘ (Fin.val : Fin x.1 → ℕ) = g := funext fun i => hπ i (Finset.mem_univ i)
  obtain ⟨F, S, hF, hS, he⟩ := hx.isGoodComplex.image (e := ⇑π) π.injective.injOn
  have he' : withPoints F S = Finset.image g '' Stellar.baseFaces x.2.1 := by
    rw [← he, _root_.Pachner.rename, Set.image_image]
    simp only [Finset.image_image, hπ']
  obtain ⟨-, σ, hσ, hc⟩ :=
    Presents.exists_isSignChain (x := x) ⟨g, hg, he', rfl⟩ hF
  exact ⟨F, S, σ, hg, hF, hS, hσ, he', hc⟩

/-- A renamed reading. -/
theorem IsReading.image {x : OrientedComplex} {g : Fin x.1 → ℕ} {F : Finset (Finset ℕ)}
    {S : Finset ℕ} {σ : Finset ℕ → ℤˣ} (h : IsReading x g F S σ) (π : Equiv.Perm ℕ) :
    IsReading x (π ∘ g) (F.image (Finset.image π)) (S.image π) (relabelSign π σ) := by
  refine ⟨π.injective.comp h.injective,
    h.good.image (S := Set.univ) π.injective.injOn fun _ _ => Set.subset_univ _,
    fun z hz f hf hzf => ?_,
    ((IsClosedSigned.of_isPseudoFacets h.good.toPseudo h.coherent).image π).coherent, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hf
    exact h.apart a ha b hb (π.injective.mem_finset_image.1 hzf)
  · rw [← image_withPoints, h.faces, Set.image_image]
    simp only [Finset.image_image]
  rw [← Stellar.push_push]
  intro t
  obtain ⟨r, rfl⟩ : ∃ r, ⇑π ∘ r = t :=
    ⟨π.symm ∘ t, funext fun i => π.apply_symm_apply (t i)⟩
  have hval : Stellar.push π (Stellar.push g (Stellar.topChain x.2.2)) (π ∘ r) =
      Stellar.push g (Stellar.topChain x.2.2) r :=
    Finsupp.mapDomain_apply π.injective.comp_left _ _
  have himg : Finset.univ.image (⇑π ∘ r) = (Finset.univ.image r).image π :=
    (Finset.image_image).symm
  have hiff : Injective (⇑π ∘ r) ∧ Finset.univ.image (⇑π ∘ r) ∈ F.image (Finset.image π) ↔
      Injective r ∧ Finset.univ.image r ∈ F := by
    rw [π.injective.of_comp_iff, himg, (Finset.image_injective π.injective).mem_finset_image]
  refine ⟨fun ht => ?_, fun ht => hval.trans ((h.chain r).2 (mt hiff.2 ht))⟩
  rw [hval, (h.chain r).1 (hiff.1 ht), himg, relabelSign_image,
    tupleSign_comp_left (hiff.1 ht).1 π.injective]
  exact congrArg Units.val
    ((by decide : ∀ p s t : ℤˣ, t * s = p * t * (p * s)) _ _ _)

/-- Readings of two complexes whose orientations agree have equal signs on common 4-simplices. -/
theorem IsReading.sign_eq {x y : OrientedComplex} {φ : Fin x.1 ↪ ℕ} {ψ : Fin y.1 ↪ ℕ}
    {F F' : Finset (Finset ℕ)} {S S' : Finset ℕ} {σ σ' : Finset ℕ → ℤˣ}
    (h : IsReading x φ F S σ) (h' : IsReading y ψ F' S' σ')
    (hagree : AgreeUnderRenaming φ ψ x.2.2 y.2.2) {f : Finset ℕ} (hf : f ∈ F) (hf' : f ∈ F') :
    σ' f = σ f := by
  classical
  have simplex : ∀ {z : OrientedComplex} {g : Fin z.1 → ℕ} {G : Finset (Finset ℕ)} {T : Finset ℕ}
      {τ : Finset ℕ → ℤˣ}, IsReading z g G T τ → f ∈ G →
        ∃ s : z.2.1.stdTriangulation.Simplex 4, s.1.image g = f := by
    intro z g G T τ hz hfG
    obtain ⟨r, hr, hrf⟩ : f ∈ Finset.image g '' Stellar.baseFaces z.2.1 :=
      hz.faces ▸ Or.inl (mem_complexOf hfG)
    have h5 : r.card = 5 := by
      rw [← Finset.card_image_of_injective r hz.injective, hrf, hz.good.card_eq f hfG]
    exact ⟨⟨r, hr.resolve_left (Finset.card_pos.1 (by omega)).ne_empty, h5⟩, hrf⟩
  obtain ⟨s, hs⟩ := simplex h hf
  obtain ⟨t, ht⟩ := simplex h' hf'
  set u := ⇑ψ ∘ t.vertex
  have hu : Injective u := ψ.injective.comp t.vertex.injective
  have hvert : ∀ {z : OrientedComplex} (s : z.2.1.stdTriangulation.Simplex 4),
      Finset.univ.image s.vertex = s.1 := fun s => Finset.image_orderEmbOfFin_univ _ _
  have huf : Finset.univ.image u = f := by rw [← Finset.image_image, hvert, ht]
  obtain ⟨π, hπ⟩ := exists_comp_eq hu (g := ⇑φ ∘ s.vertex)
    (by rw [huf, ← Finset.image_image, hvert, hs])
  have hc : Stellar.push φ (Stellar.topChain x.2.2) u =
      (Equiv.Perm.sign π : ℤ) * (x.2.2.sign s : ℤ) :=
    hπ ▸ push_topChain_apply φ.injective s π
  have hd : Stellar.push ψ (Stellar.topChain y.2.2) u =
      (Equiv.Perm.sign (1 : Equiv.Perm (Fin 5)) : ℤ) * (y.2.2.sign t : ℤ) :=
    push_topChain_apply ψ.injective t 1
  rw [(h.chain u).1 ⟨hu, huf.symm ▸ hf⟩, huf, ← Units.val_mul, Units.val_inj] at hc
  rw [(h'.chain u).1 ⟨hu, huf.symm ▸ hf'⟩, huf, Equiv.Perm.sign_one, ← Units.val_mul, one_mul,
    Units.val_inj, hagree s t π fun i => (congrFun hπ i).symm, ← hc] at hd
  exact mul_left_cancel hd

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S' : Pivotal P)

/-- **Starring an edge at a new vertex keeps the sum.** -/
theorem complexSum_starFacets (hI : HasLocalIdentities h S')
    (hT : IsTranspositionInvariant h S') {ω : Palette M} {R : Choice ω ℕ} (hR : R.IsComplete)
    {F : Finset (Finset ℕ)} {S : Finset ℕ} {σ : Finset ℕ → ℤˣ} {u v w : ℕ}
    (hF : IsGoodFacets F) (hσ : IsCoherent F σ) (hS : ∀ z ∈ S, ∀ f ∈ F, z ∉ f) (huv : u ≠ v)
    (hw : ∀ f ∈ F, w ∉ f) (hwS : w ∉ S) (hedge : ∃ f ∈ F, {u, v} ⊆ f)
    (f₀ : Finset ℕ → Label ω k) :
    complexSum h S' R (starSign σ u v w) (facesOf (starFacets F u v w) S) f₀ =
      complexSum h S' R σ (facesOf F S) f₀ := by
  refine (complexSum_eq_of_transGen h S' hI hT hR hF.toPseudo hσ
    (hF.transGen_starFacets huv hw hedge hσ) (fun z hz g hg hzg => ?_) f₀).symm
  have hzw : z ≠ w := fun e => hwS (e ▸ hz)
  rcases Finset.mem_union.1 hg with hg | hg
  · rcases Finset.mem_union.1 hg with hg | hg
    · exact hS z hz g (Finset.mem_filter.1 hg).1 hzg
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      exact hS z hz f (Finset.mem_filter.1 hf).1
        (Finset.mem_of_mem_erase ((Finset.mem_insert.1 hzg).resolve_left hzw))
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    exact hS z hz f (Finset.mem_filter.1 hf).1
      (Finset.mem_of_mem_erase ((Finset.mem_insert.1 hzg).resolve_left hzw))

/-- `z` is the sum of the oriented complex `x` numbered by `g` for every complete choice of
representatives. -/
def HasValue (x : OrientedComplex) (g : Fin x.1 → ℕ) (z : k) : Prop :=
  ∀ F S σ, IsReading x g F S σ → ∀ (ρ : Palette M) (R : Choice ρ ℕ), R.IsComplete →
    ∀ f₀ : Finset ℕ → Label ρ k, complexSum h S' R σ (facesOf F S) f₀ = z

variable {h S'}

/-- The value does not depend on the numbering. -/
theorem HasValue.congr_numbering (hT : IsTranspositionInvariant h S') {x : OrientedComplex}
    {g g' : Fin x.1 → ℕ} (hg : Injective g) {z : k} (hz : HasValue h S' x g z) :
    HasValue h S' x g' z := by
  intro F S σ hr ρ R hR f₀
  obtain ⟨π, hπ, he⟩ := exists_isReorderable_eqOn h S' hT (T := (Finset.univ : Finset (Fin x.1)))
    hr.injective.injOn hg.injOn
  obtain ⟨N, hFN, hSN⟩ := exists_subset_range F S
  obtain ⟨ρ', R', hR', key⟩ := hπ N ρ R hR
  obtain ⟨l⟩ := nonempty_label_of_isComplete (k := k) hR' (f₀ ∅)
  rw [key F S σ (IsClosedSigned.of_isPseudoFacets hr.good.toPseudo hr.coherent) hFN hSN f₀
    fun _ => l]
  have he' : ⇑π ∘ g' = g := funext fun i => he i (Finset.mem_univ i)
  exact hz _ _ _ (he' ▸ hr.image π) ρ' R' hR' _

/-- An exchange at two or more vertices keeps the sum. -/
theorem complexSum_eq_of_exchange (hI : HasLocalIdentities h S')
    (hT : IsTranspositionInvariant h S') {x y : OrientedComplex} {g : Fin x.1 → ℕ}
    {g' : Fin y.1 → ℕ} {F F' : Finset (Finset ℕ)} {S S₁ : Finset ℕ} {σ σ' : Finset ℕ → ℤˣ}
    (hx : IsReading x g F S σ) (hy : IsReading y g' F' S₁ σ')
    (hagree : ∀ f ∈ F, f ∈ F' → σ' f = σ f) {A Q : Finset ℕ} (hA : 2 ≤ A.card)
    (hex : _root_.Pachner.IsExchange (withPoints F S) A Q)
    (hadm : _root_.Pachner.IsAdmissible (some 5) (withPoints F S) A Q)
    (hfin : _root_.Pachner.IsFiniteComplex (withPoints F S))
    (he : withPoints F' S₁ = _root_.Pachner.exchange (withPoints F S) A Q)
    {ω : Palette M} {R : Choice ω ℕ} (hR : R.IsComplete) (f₀ : Finset ℕ → Label ω k) :
    complexSum h S' R σ (facesOf F S) f₀ = complexSum h S' R σ' (facesOf F' S₁) f₀ := by
  classical
  obtain ⟨hcan, hS⟩ := canMove_of_exchange hx.good.card_eq hx.apart hex hadm hfin hA
  obtain ⟨-, -, he'⟩ := exchange_withPoints hx.good.toPseudo hcan hA hS
  obtain ⟨rfl, rfl⟩ := withPoints_inj hy.good.card_eq (hx.good.toPseudo.flip hcan).card_eq
    hy.apart hS (he.trans he'.symm)
  exact complexSum_eq_of_signedMove h S' hI hT hR hx.good.toPseudo hx.coherent
    (signedMove_of_isCoherent hx.good.toPseudo hcan hA hx.coherent hy.coherent hagree) hS f₀

/-- **An oriented bistellar step hands the value on.** -/
theorem HasValue.of_step (hI : HasLocalIdentities h S') (hT : IsTranspositionInvariant h S')
    {x y : OrientedComplex} (hx : HasSphereVertexLinks x) (hxy : IsOrientedBistellarStep x y)
    {z : k} (hz : HasValue h S' x Fin.val z) : HasValue h S' y Fin.val z := by
  classical
  obtain ⟨φ, ψ, hstep, hagree⟩ := hxy
  refine HasValue.congr_numbering hT ψ.injective ?_
  intro F' S₁ σ' hy ρ R hR f₀
  obtain ⟨F, S, σ, hr⟩ := exists_isReading hx φ.injective
  have hz' : complexSum h S' R σ (facesOf F S) f₀ = z :=
    hz.congr_numbering hT Fin.val_injective F S σ hr ρ R hR f₀
  have hsigns : ∀ f ∈ F, f ∈ F' → σ' f = σ f := fun f => hr.sign_eq hy hagree
  have haug : ∀ {v : OrientedComplex} {χ : Fin v.1 ↪ ℕ} {G : Finset (Finset ℕ)} {T : Finset ℕ}
      {τ : Finset ℕ → ℤˣ}, IsReading v χ G T τ →
      _root_.Pachner.augment (v.2.1.toPreAbstractSimplicialComplex.map χ) = withPoints G T :=
    fun hv => (_root_.Pachner.augment_map _ _).trans hv.faces.symm
  rw [← hz']
  rcases hstep with he | hmove
  · obtain ⟨rfl, rfl⟩ := withPoints_inj hr.good.card_eq hy.good.card_eq hr.apart hy.apart
      (((haug hr).symm.trans (congrArg _root_.Pachner.augment he)).trans (haug hy))
    exact complexSum_congr_sign h S' R (fun f hf hf5 => by
      rcases mem_facesOf.1 hf with (rfl | ⟨g, hg, hfg⟩) | ⟨b, -, rfl⟩
      · simp at hf5
      · obtain rfl := Finset.eq_of_subset_of_card_le hfg (by rw [hr.good.card_eq g hg, hf5])
        exact hsigns f hg hg
      · simp at hf5) f₀
  obtain ⟨A, Q, hex, hadm, he⟩ := _root_.Pachner.exists_exchange_of_isBistellarMoveOfDim hmove
  rw [haug hr] at hex hadm he
  rw [haug hy] at he
  have hfin : _root_.Pachner.IsFiniteComplex (withPoints F S) :=
    Presents.isFiniteComplex (x := x) ⟨φ, φ.injective, hr.faces, rfl⟩
  by_cases hA : 2 ≤ A.card
  · exact (complexSum_eq_of_exchange hI hT hr hy hsigns hA hex hadm hfin he hR f₀).symm
  -- a move that takes a vertex away is the reverse of one at five vertices
  have h6 : A.card + Q.card = 6 := (hadm 5 rfl).1
  refine complexSum_eq_of_exchange hI hT hy hr (fun f h1 h2 => (hsigns f h2 h1).symm)
    (show 2 ≤ Q.card by omega) (he.symm ▸ hex.symm hfin) ?_
    (Presents.isFiniteComplex (x := y) ⟨ψ, ψ.injective, hy.faces, rfl⟩)
    (by rw [he]; exact (hex.exchange_exchange hfin).symm) hR f₀
  intro e he'
  refine ⟨(add_comm _ _).trans (hadm e he').1, fun w hQw hAw hm => ?_⟩
  rw [he] at hm
  exact (hadm e he').2 w hAw hQw
    ((hex.union_mem_exchange_iff_of_disjoint hfin hAw hQw).1 hm)

/-- **Chains of oriented bistellar steps hand the value on.** -/
theorem HasValue.of_reflTransGen (hI : HasLocalIdentities h S')
    (hT : IsTranspositionInvariant h S') {x y : OrientedComplex} (hx : HasSphereVertexLinks x)
    (hxy : Relation.ReflTransGen IsOrientedBistellarStep x y) {z : k}
    (hz : HasValue h S' x Fin.val z) : HasValue h S' y Fin.val z := by
  induction hxy with
  | refl => exact hz
  | tail hxb hs ih => exact ih.of_step hI hT (hasSphereVertexLinks_of_reflTransGen hx hxb) hs

end DouglasReutter.Locality
