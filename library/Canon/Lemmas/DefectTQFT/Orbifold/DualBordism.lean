import Canon.Lemmas.DefectTQFT.Bord.Disjoint
import Canon.Lemmas.DefectTQFT.Orbifold.DatumModels
import Canon.Lemmas.DefectTQFT.Orbifold.EndModel

/-!
# Decorated duals as objects and bordisms

For an orbifold datum the decorated dual of an oriented complex whose links are spheres is an
object, and that of an oriented filling whose boundary values are those of the ends, reversed at
the incoming one, is a bordism between them. The ends may be numbered in any way.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main results

* `DefectTQFT.OrbifoldDatum.exists_defectObj_natDual`: the objects.
* `DefectTQFT.OrbifoldDatum.exists_defectBordism_natDual`: the bordisms.
-/

noncomputable section

open Finset Pachner CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u w

namespace OrbifoldLabels

variable {n c : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The vertices of a dual are the numbers of the simplices of the allowed dimensions. -/
theorem mem_vertices_natDual {K : Set (Finset ℕ)} {hK : IsFiniteComplex K} {o : List ℕ → ℤˣ}
    {x : ℕ} : x ∈ (A.natDual c K hK o).vertices ↔
      Finset.equivBitIndices x ∈ K ∧ (Finset.equivBitIndices x).Nonempty ∧
        (Finset.equivBitIndices x).card + c ≤ n + 1 := by
  have e : natChainOf {x} = {Finset.equivBitIndices x} := by rw [natChainOf, image_singleton]
  change (A.natLabel c K o {x}).isSome ↔ _
  unfold natLabel
  split_ifs with h
  · rw [e] at h
    refine iff_of_true rfl ⟨(h.1.2.1 _ (e ▸ mem_singleton_self _)).1,
      (h.1.2.1 _ (e ▸ mem_singleton_self _)).2, h.2 _ (mem_singleton_self _)⟩
  · refine iff_of_false (by simp) fun ⟨h₁, h₂, h₃⟩ => h ⟨⟨singleton_nonempty _, ?_, ?_⟩, ?_⟩
    · intro t ht
      rw [e, mem_singleton] at ht
      exact ht ▸ ⟨h₁, h₂⟩
    · rw [e, coe_singleton]
      exact IsChain.singleton
    · intro t ht
      rw [e, mem_singleton] at ht
      exact ht ▸ h₃

/-- The dual of a part as an end has the labels of the dual of the whole. -/
theorem natLabel_end {B K : Set (Finset ℕ)} (h : B ⊆ K) (o o' : List ℕ → ℤˣ) {u : Finset ℕ}
    (hu : (A.natLabel 1 B o' u).isSome) : A.natLabel 0 K o u = A.natLabel 1 B o' u := by
  simp only [natLabel] at hu ⊢
  split_ifs at hu with hc
  · have hc' : IsNatChain K u :=
      ⟨hc.1.1, fun t ht => ⟨h (hc.1.2.1 t ht).1, (hc.1.2.1 t ht).2⟩, hc.1.2.2⟩
    rw [if_pos ⟨hc', fun t ht => by have := hc.2 t ht; omega⟩, if_pos hc]
    have := hc.2 _ (dualCell_spec hc.1.2.2 hc.1.nonempty_chain).1
    exact congrArg some (A.stratum_eq (by omega) _ _)
  · simp at hu

end OrbifoldLabels

/-- Reordering the tail of an alternating function multiplies the sum over the first entry by the
sign. -/
theorem finsum_cons_perm {d : ℕ} {ω : (Fin (d + 1) → ℕ) → ℤ}
    (hω : ∀ g (τ : Equiv.Perm (Fin (d + 1))), ω (g ∘ τ) = (Equiv.Perm.sign τ : ℤ) * ω g)
    (h : Fin d → ℕ) (π : Equiv.Perm (Fin d)) :
    ∑ᶠ x, ω (Fin.cons x (h ∘ π)) = (Equiv.Perm.sign π : ℤ) * ∑ᶠ x, ω (Fin.cons x h) := by
  rw [mul_finsum]
  refine finsum_congr fun x => ?_
  have := hω (Fin.cons x h) (Equiv.Perm.decomposeFin.symm (0, π))
  rw [Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul] at this
  rw [← this]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [Equiv.Perm.decomposeFin_symm_apply_zero]
  | succ i => simp [Equiv.Perm.decomposeFin_symm_apply_succ]

/-- The link of a face in a union with a complex without common vertices. -/
theorem link_union_of_disjoint {B C : Set (Finset ℕ)} (hC : IsFiniteComplex C)
    (hd : Disjoint (vertexSet B) (vertexSet C)) {t : Finset ℕ} {x : ℕ} (hx : x ∈ t)
    (hxB : x ∈ vertexSet B) : Pachner.link (B ∪ C) t = Pachner.link B t := by
  ext s
  refine ⟨fun h => ⟨h.1, h.2.resolve_right fun hs => ?_⟩, fun h => ⟨h.1, Or.inl h.2⟩⟩
  exact Set.disjoint_left.1 hd hxB (hC.subset_vertexSet hs (mem_union_left _ hx))

namespace OrbifoldDatum

variable {n : ℕ} {D : DefectData.{u} n} {k : Type w} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided] (A : OrbifoldDatum Z)

/-- The dual of an oriented complex with spheres as links is an object. -/
theorem exists_defectObj_natDual {N : ℕ} (hN : N + 1 = n) {K : Set (Finset ℕ)}
    (hK : IsFiniteComplex K) {σ : Finset ℕ → ℤˣ} {ω : (Fin (N + 1) → ℕ) → ℤ}
    (hlink : ∀ s ∈ K, s.Nonempty → s.card ≤ N + 1 →
      IsSphere (N + 1 - s.card) (Pachner.link K s))
    (hcyc : ∀ s ∈ K, s.Nonempty → IsCycleAround N K s σ ω) :
    ∃ M : DefectObj D, M.complex = A.toOrbifoldLabels.natDual 1 K hK (natSign σ) := by
  refine ⟨⟨A.toOrbifoldLabels.natDual 1 K hK (natSign σ), fun v hv => ?_⟩, rfl⟩
  obtain ⟨hmem, hne, hcard⟩ := (A.toOrbifoldLabels.mem_vertices_natDual).1 hv
  have := A.isModelledAt_natDual_one hN hK hmem hne (by omega) (hlink _ hmem hne (by omega))
    (hcyc _ hmem hne)
  rwa [Equiv.symm_apply_apply] at this

/-- The cone at a vertex of an end, relative to the numbering of the end. -/
theorem cone_natDual {B B₁ B₂ K : Set (Finset ℕ)} (hB : B = B₁ ∪ B₂) (hK : IsFilling n B K)
    (hB₁ : IsFiniteComplex B₁) (hB₂ : IsFiniteComplex B₂)
    (hd : Disjoint (vertexSet B₁) (vertexSet B₂)) {σ σ₁ : Finset ℕ → ℤˣ}
    {ω : (Fin (n + 1) → ℕ) → ℤ} (hω : IsOrientation n B K ω)
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ K →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g) {κ : ℤˣ}
    (hsum : ∀ f : Fin n → ℕ, Function.Injective f → univ.image f ∈ B₁ →
      ∑ᶠ y, ω (Fin.cons y f) = ((κ * natSign σ₁ (List.ofFn f) : ℤˣ) : ℤ))
    {M : DefectObj D} {f₁ : ℕ → ℕ} (hf₁ : Set.InjOn f₁ M.complex.vertices)
    (hM : A.toOrbifoldLabels.natDual 1 B₁ hB₁ (natSign σ₁) = M.complex.map f₁)
    {v : ℕ} (hv : v ∈ M.complex.vertices) :
    StratifiedComplex.EquivalentRel (M.complex.link v).faces
      ((A.toOrbifoldLabels.natDual 0 K hK.isFiniteComplex (natSign σ)).link (f₁ v), f₁)
      (M.complex.endCone v κ, (· + 1)) := by
  set L := A.toOrbifoldLabels
  set M' := L.natDual 1 B₁ hB₁ (natSign σ₁)
  have hv' : f₁ v ∈ M'.vertices := by
    rw [hM, StratifiedComplex.vertices_map hf₁]
    exact Set.mem_image_of_mem _ hv
  obtain ⟨hmem, hne, -⟩ := L.mem_vertices_natDual.1 hv'
  obtain ⟨x, hx⟩ := id hne
  have h := L.equivalentRel_natDual_end hK hB₁ (hB ▸ Set.subset_union_left) hω hσ κ hmem hne
    (by rw [hB]; exact (link_union_of_disjoint hB₂ hd hx (hB₁.subset_vertexSet hmem hx)).symm)
    fun f hf hm _ => hsum f hf hm
  rw [Equiv.symm_apply_apply] at h
  set back := Function.invFunOn f₁ M.complex.vertices
  have hback : ∀ w ∈ M.complex.vertices, back (f₁ w) = w := fun w hw =>
    hf₁.leftInvOn_invFunOn hw
  have hinj : Set.InjOn back M'.vertices := by
    rw [hM, StratifiedComplex.vertices_map hf₁]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hback a ha, hback b hb] at e
    rw [e]
  have hinj' : Set.InjOn back (f₁ '' M.complex.vertices) := by
    rwa [← StratifiedComplex.vertices_map hf₁, ← hM]
  have hmap : M'.map back = M.complex := by
    rw [hM, StratifiedComplex.map_map hf₁ hinj',
      StratifiedComplex.map_congr (f := back ∘ f₁) (g := id) (fun w hw => hback w hw)
        (hinj'.comp hf₁ (Set.mapsTo_image _ _)), StratifiedComplex.map_id]
  have h' := h.transport (f := back) (g := id) (m' := f₁) hinj hv' (Set.injOn_id _) fun w hw => by
    change w ∈ M'.vertices at hw
    rw [hM, StratifiedComplex.vertices_map hf₁] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    rw [hback a ha]
    rfl
  rwa [StratifiedComplex.map_id, hmap, hback v hv] at h'

/-- The dual of an oriented filling, whose boundary values are those of two ends, the incoming
one reversed, is a bordism between their duals. -/
theorem exists_defectBordism_natDual {B₁ B₂ K : Set (Finset ℕ)} (hB₁ : IsFiniteComplex B₁)
    (hB₂ : IsFiniteComplex B₂) (hK : IsFilling n (B₁ ∪ B₂) K)
    (hd : Disjoint (vertexSet B₁) (vertexSet B₂)) {σ σ₁ σ₂ : Finset ℕ → ℤˣ}
    {ω : (Fin (n + 1) → ℕ) → ℤ} (hω : IsOrientation n (B₁ ∪ B₂) K ω)
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ K →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g)
    (hin : ∀ f : Fin n → ℕ, Function.Injective f → univ.image f ∈ B₁ →
      ∑ᶠ y, ω (Fin.cons y f) = ((-1 * natSign σ₁ (List.ofFn f) : ℤˣ) : ℤ))
    (hout : ∀ f : Fin n → ℕ, Function.Injective f → univ.image f ∈ B₂ →
      ∑ᶠ y, ω (Fin.cons y f) = ((1 * natSign σ₂ (List.ofFn f) : ℤˣ) : ℤ))
    {M N : DefectObj D} {f₁ f₂ : ℕ → ℕ} (hf₁ : Set.InjOn f₁ M.complex.vertices)
    (hf₂ : Set.InjOn f₂ N.complex.vertices)
    (hM : A.toOrbifoldLabels.natDual 1 B₁ hB₁ (natSign σ₁) = M.complex.map f₁)
    (hN : A.toOrbifoldLabels.natDual 1 B₂ hB₂ (natSign σ₂) = N.complex.map f₂) :
    ∃ W : DefectBordism M N,
      W.complex = A.toOrbifoldLabels.natDual 0 K hK.isFiniteComplex (natSign σ) ∧
        W.inMap = f₁ ∧ W.outMap = f₂ := by
  classical
  set L := A.toOrbifoldLabels
  have himg : ∀ {B : Set (Finset ℕ)} {hB : IsFiniteComplex B} {o : List ℕ → ℤˣ} {P : DefectObj D}
      {f : ℕ → ℕ}, Set.InjOn f P.complex.vertices → L.natDual 1 B hB o = P.complex.map f →
      ∀ {x : ℕ}, x ∈ f '' P.complex.vertices ↔ Finset.equivBitIndices x ∈ B ∧
        (Finset.equivBitIndices x).Nonempty ∧ (Finset.equivBitIndices x).card + 1 ≤ n + 1 := by
    intro B hB o P f hf e x
    rw [← StratifiedComplex.vertices_map hf, ← e, L.mem_vertices_natDual]
  have hlabel : ∀ {B : Set (Finset ℕ)} {hB : IsFiniteComplex B} {o : List ℕ → ℤˣ} {P : DefectObj D}
      {f : ℕ → ℕ}, B ⊆ B₁ ∪ B₂ → Set.InjOn f P.complex.vertices →
      L.natDual 1 B hB o = P.complex.map f → ∀ s ∈ P.complex.faces,
        (L.natDual 0 K hK.isFiniteComplex (natSign σ)).label (s.image f) =
          P.complex.label s := by
    intro B hB o P f hsub hf e s hs
    have h := StratifiedComplex.label_map_image hf (StratifiedComplex.subset_vertexFinset hs)
    rw [← e] at h
    refine (L.natLabel_end (hsub.trans hK.bound_subset) _ _ ?_).trans h
    change ((L.natDual 1 B hB o).label (s.image f)).isSome
    rw [h]
    exact hs
  refine ⟨{
    complex := L.natDual 0 K hK.isFiniteComplex (natSign σ)
    inMap := f₁
    outMap := f₂
    injOn_in := hf₁
    injOn_out := hf₂
    label_in := hlabel Set.subset_union_left hf₁ hM
    label_out := hlabel Set.subset_union_right hf₂ hN
    disjoint_ends := Set.disjoint_left.2 fun x h₁ h₂ => ?_
    isModelled := fun v hv hv₁ hv₂ => ?_
    cone_in := fun v hv => A.cone_natDual rfl hK hB₁ hB₂ hd hω hσ hin hf₁ hM hv
    cone_out := fun v hv =>
      A.cone_natDual (Set.union_comm _ _) hK hB₂ hB₁ hd.symm hω hσ hout hf₂ hN hv }, rfl, rfl, rfl⟩
  · obtain ⟨h₁, ⟨y, hy⟩, -⟩ := (himg hf₁ hM).1 h₁
    exact Set.disjoint_left.1 hd (hB₁.subset_vertexSet h₁ hy)
      (hB₂.subset_vertexSet ((himg hf₂ hN).1 h₂).1 hy)
  · obtain ⟨hmem, hne, hcard⟩ := L.mem_vertices_natDual.1 hv
    have hnB : Finset.equivBitIndices v ∉ B₁ ∪ B₂ := fun h => by
      have hle := (hK.isSphere_link_bound _ h hne).1
      rcases h with h | h
      · exact hv₁ ((himg hf₁ hM).2 ⟨h, hne, by omega⟩)
      · exact hv₂ ((himg hf₂ hN).2 ⟨h, hne, by omega⟩)
    have := A.isModelledAt_natDual_zero hK.isFiniteComplex hmem hne (by omega)
      (hK.isSphere_link _ hmem hnB) (IsCycleAround.of_isOrientation hω hσ
        (fun ht hu => hK.isFiniteComplex_bound.mem_of_subset ht hu) hnB)
    rwa [Equiv.symm_apply_apply] at this

end OrbifoldDatum

end DefectTQFT

end
