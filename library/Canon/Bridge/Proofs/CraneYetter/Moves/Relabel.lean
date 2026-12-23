import Canon.Bridge.Proofs.CraneYetter.Moves.Swap

/-!
# The sum does not depend on the names and the order of the vertices

Every renaming of the vertices is an order-preserving one after a permutation, and the
transpositions of neighbours generate the permutations of the finitely many vertices.

## Main results

* `CraneYetter.Bridge.facetSum_image`: invariance under renamings.
-/

open CategoryTheory Canon Canon.StateSum

namespace CraneYetter.Bridge

universe w v u t t' i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] [Nonempty ι] [DecidableEq ι] {J : ι → C}
  {V : Type t} {W : Type t'} [LinearOrder V] [LinearOrder W] {P : Finset (Fin 5 → V)}

omit [LinearOrder W] in
/-- Images under maps that agree on the vertices agree. -/
theorem image_congr_verts [DecidableEq W] {g g' : V → W}
    (h : Set.EqOn g g' (Facets.verts P)) : P.image (g ∘ ·) = P.image (g' ∘ ·) :=
  Finset.image_congr fun t ht => funext fun a =>
    h (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)

omit [LinearOrder W] in
/-- The vertices of an image. -/
theorem verts_image [DecidableEq W] (g : V → W) :
    Facets.verts (P.image (g ∘ ·)) = (Facets.verts P).image g := by
  ext x
  simp only [Facets.verts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, rfl⟩
    exact ⟨t a, ⟨t, ht, a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, a, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, a, rfl⟩

/-- A permutation of numbered points as a map of all points. -/
def permOn {S : Finset V} {n : ℕ} (o : Fin n ≃o S) (e : Equiv.Perm (Fin n)) (v : V) : V :=
  if h : v ∈ S then o (e (o.symm ⟨v, h⟩)) else v

omit [LinearOrder W] in
/-- On the numbered points the map is the permutation. -/
theorem permOn_apply {S : Finset V} {n : ℕ} (o : Fin n ≃o S) (e : Equiv.Perm (Fin n)) (a : Fin n) :
    permOn o e (o a) = o (e a) := by
  simp [permOn]

/-- A permutation of the vertices does not change the sum. -/
theorem facetSum_image_permOn (hJ : IsCompleteSimpleFamily k J) {S : Finset V} {n : ℕ}
    (o : Fin n ≃o S) (e : Equiv.Perm (Fin n)) :
    ∀ P : Finset (Fin 5 → V), Facets.IsClosed P → Facets.verts P ⊆ S →
      facetSum k J (P.image (permOn o e ∘ ·)) = facetSum k J P := by
  have hid : ∀ P : Finset (Fin 5 → V), Facets.verts P ⊆ S →
      P.image (permOn o 1 ∘ ·) = P := fun P hS => by
    rw [image_congr_verts (g' := id) fun v hv => by simp [permOn, hS hv]]
    simp
  cases n with
  | zero => intro P _ hS; rw [Subsingleton.elim e 1, hid P hS]
  | succ n =>
    have he : e ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction he using Submonoid.closure_induction with
    | mem e he =>
      obtain ⟨i, rfl⟩ := he
      intro P hP hS
      have hlt : (o i.castSucc : V) < o i.succ := o.strictMono Fin.castSucc_lt_succ
      rw [image_congr_verts (g' := Equiv.swap (o i.castSucc : V) (o i.succ)) fun v hv => ?_]
      · refine facetSum_image_swap hJ hP hlt fun z hz h => ?_
        obtain ⟨a, ha⟩ := o.surjective ⟨z, hS hz⟩
        rw [show z = o a from congrArg Subtype.val ha.symm, Subtype.coe_lt_coe, Subtype.coe_lt_coe,
          o.lt_iff_lt, o.lt_iff_lt, Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h
        omega
      · obtain ⟨a, ha⟩ := o.surjective ⟨v, hS hv⟩
        rw [show v = o a from congrArg Subtype.val ha.symm, permOn_apply]
        exact (Subtype.val_injective.comp o.injective).map_swap _ _ a
    | one => intro P _ hS; rw [hid P hS]
    | mul e₁ e₂ _ _ ih₁ ih₂ =>
      intro P hP hS
      have hmaps : ∀ v ∈ Facets.verts P, permOn o e₂ v ∈ S := fun v hv => by
        simp [permOn, hS hv]
      have hinj : Set.InjOn (permOn o e₂) (Facets.verts P) := fun v hv v' hv' h => by
        simp only [permOn, hS hv, hS hv', dite_true, Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq,
          Subtype.mk.injEq] at h
        exact h
      have hc := isClosed_image hP hinj
      have hS' : Facets.verts (P.image (permOn o e₂ ∘ ·)) ⊆ S := by
        rw [verts_image]
        exact Finset.image_subset_iff.2 hmaps
      rw [← ih₂ P hP hS, ← ih₁ _ hc hS', Finset.image_image]
      refine congrArg (facetSum k J) (image_congr_verts (g := permOn o (e₁ * e₂))
        (g' := permOn o e₁ ∘ permOn o e₂) fun v hv => ?_)
      simp [permOn, hS hv]

/-- A renaming of the vertices does not change the sum. -/
theorem facetSum_image (hJ : IsCompleteSimpleFamily k J) (hP : Facets.IsClosed P) {g : V → W}
    (hg : Set.InjOn g (Facets.verts P)) : facetSum k J (P.image (g ∘ ·)) = facetSum k J P := by
  set S := Facets.verts P with hS
  set S' := S.image g
  let o := S.orderIsoOfFin (rfl : S.card = S.card)
  let o' := S'.orderIsoOfFin (Finset.card_image_of_injOn hg : S'.card = S.card)
  let e₀ : Fin S.card → Fin S.card := fun a =>
    o'.symm ⟨g (o a), Finset.mem_image_of_mem g (o a).2⟩
  have he₀ : Function.Injective e₀ := fun a b h => by
    have := congrArg (fun c => (o' c : W)) h
    simp only [e₀, OrderIso.apply_symm_apply] at this
    exact o.injective (Subtype.ext (hg (o a).2 (o b).2 this))
  let e : Equiv.Perm (Fin S.card) := Equiv.ofBijective e₀ (Finite.injective_iff_bijective.1 he₀)
  let μ : V → W := fun v => if h : v ∈ S then o' (o.symm ⟨v, h⟩) else g v
  have hμ : StrictMonoOn μ S := fun v hv v' hv' h => by
    simp only [μ, Finset.mem_coe.1 hv, Finset.mem_coe.1 hv', dite_true, Subtype.coe_lt_coe,
      o'.lt_iff_lt, o.symm.lt_iff_lt]
    exact h
  have hv : Facets.verts (P.image (permOn o e ∘ ·)) ⊆ S := by
    rw [verts_image]
    exact Finset.image_subset_iff.2 fun v hv => by simp [permOn, hS ▸ hv]
  rw [← facetSum_image_permOn hJ o e P hP hS.symm.subset,
    ← facetSum_image_strictMonoOn (g := μ) (hμ.mono (Finset.coe_subset.2 hv)), Finset.image_image]
  refine congrArg (facetSum k J)
    (image_congr_verts (g := g) (g' := μ ∘ permOn o e) fun v hv => ?_)
  obtain ⟨a, ha⟩ := o.surjective ⟨v, hv⟩
  rw [show v = o a from congrArg Subtype.val ha.symm]
  simp [μ, permOn_apply, e, e₀]

end CraneYetter.Bridge
