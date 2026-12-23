import Canon.Lemmas.Bordism.Torus.HandleCuts
import Canon.Lemmas.Bordism.Torus.ProductClosed
import Canon.Lemmas.Bordism.Torus.ProductCuts
import Canon.Lemmas.Bordism.Torus.ProductPullback
import Canon.Lemmas.HigherCat.TwoFold.Rules

/-!
# Levels that are products of spheres

A 1-morphism given by a function `f` on a vector space with any structure and a constant first
function is invertible as soon as the band of values of `f` over it is identified with a product
of spheres times an interval and the closed cylinders on that product are invertible.

## Main results

* `HigherBord.StructuredSubset.invHor_cell_of_band`: the criterion.
* `HigherBord.StructuredSubset.invObj_horFace_cell_of_ne`: the ends are empty.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

namespace StructuredSubset

/-- An end of a 1-morphism whose first function misses the strip there has an invertible
value. -/
theorem invObj_horFace_cell_of_ne (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts 1 0} (h : N.Fits f I) (i : Fin 2)
    (hne : ∀ v ∈ N.carrier, ¬(I.left 0 ((SimplexCategory.δ i).toOrderHom 0) < f v 0 ∧
      f v 0 < I.right 0 ((SimplexCategory.δ i).toOrderHom 0))) :
    InvObj C Z ((N.cell f hf I h).horFace i).toObj := by
  have e : (N.cell f hf I h).horFace i = N.cell f hf (I.select (SimplexCategory.δ i) (𝟙 _))
      (h.select _ _) := N.reindex_cell hf h _ _
  rw [e]
  exact N.invObj_cell_of_forall_not_inBox hC hf _ fun v hv hb => hne v hv (hb 0)

/-- **A band of levels that is a product of spheres times an interval** gives an invertible
1-morphism, if that product is invertible as a closed 1-morphism. -/
theorem invHor_cell_of_band {ι : Type} [Fintype ι] {a : ι → ℕ} (hn : n = ∑ i, a i + 1)
    (hC : IsSymmetricMonoidalComplete C) (hP : Torus.ClosedInvertible Z a)
    (N : StructuredSubset F E n V) (hN : N.carrier = univ)
    {f : V → ℝ} (hf : ContDiff ℝ ∞ f) {lo hi c : ℝ}
    {Φ : V → Torus.LineSpace a} {Ψ : Torus.LineSpace a → V}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hfΦ : ∀ v, f v ∈ Ioo lo hi →
      (Φ v).1 ∈ Torus.sphereProd a ∧ (Φ v).2 = f v ∧ Ψ (Φ v) = v)
    (hfΨ : ∀ z, z.1 ∈ Torus.sphereProd a → z.2 ∈ Ioo lo hi → f (Ψ z) = z.2 ∧ Φ (Ψ z) = z)
    {I : Cuts 1 0} (hc₀ : I.right 0 0 < c) (hc₁ : c < I.left 0 1) (hlo : lo < I.left 1 0)
    (hhi : I.right 1 0 < hi) (h : N.Fits (fun v => ![c, f v]) I) :
    InvHor C Z (N.cell _ (contDiff_pair contDiff_const hf) I h) := by
  obtain ⟨m, hm, hm'⟩ := exists_between hlo
  obtain ⟨M, hM, hM'⟩ := exists_between hhi
  have hIlt : I.left 1 0 < I.right 1 0 := (I 1).lt 0 _
  set S := Torus.sphereProd a ×ˢ (univ : Set ℝ) with hS
  have hSsub : IsSubmanifold n S := by
    have := Torus.isSubmanifold_sphereProd (W := ℝ) a
    rwa [Module.finrank_self, ← hn] at this
  let cl : Torus.LineSpace a → Torus.LineSpace a := fun z => (z.1, max m (min M z.2))
  have hcl : Continuous cl :=
    continuous_fst.prodMk (continuous_const.max (continuous_const.min continuous_snd))
  have hclS : ∀ z ∈ S, cl z ∈ S ∩ Prod.snd ⁻¹' Ioo lo hi := fun z hz =>
    ⟨⟨hz.1, mem_univ _⟩, hm.trans_le (le_max_left _ _),
      max_lt (hm'.trans (hIlt.trans (hM.trans hM'))) ((min_le_left _ _).trans_lt hM')⟩
  have hclt : ∀ z ∈ S, tangentSpace S (cl z) = tangentSpace S z := fun z hz => by
    ext u
    rw [Torus.mem_tangentSpace_sphereProd (W := ℝ) hz.1,
      Torus.mem_tangentSpace_sphereProd (W := ℝ) (show (cl z).1 ∈ Torus.sphereProd a from hz.1)]
  have hsub : Ioo m M ⊆ Ioo lo hi := fun t ht => ⟨hm.trans ht.1, ht.2.trans hM'⟩
  have hkM : MapsTo Ψ (S ∩ Prod.snd ⁻¹' Ioo lo hi) N.carrier := fun _ _ => hN ▸ mem_univ _
  have hgk : LeftInvOn Φ Ψ (S ∩ Prod.snd ⁻¹' Ioo lo hi) := fun z hz => (hfΨ z hz.1.1 hz.2).2
  set N' := N.pullChart hSsub hΨ hΦ (isOpen_Ioo.preimage continuous_snd) hkM hgk hcl hclS hclt
  have hb : Torus.Between (fun _ : Torus.LineSpace a => c) I := fun _ _ => ⟨hc₀, hc₁⟩
  refine (invHor_congr hC (?_ : (N.cell _ (contDiff_pair contDiff_const hf) I h).cls =
    (N'.cell _ (Torus.contDiff_lineFun contDiff_const) I
      (hb.fits N' rfl contDiff_const)).cls)).2 (hP N' rfl _ contDiff_const I hb)
  refine (N.piZero_mk_cell_pullChart hSsub hΨ hΦ (isOpen_Ioo.preimage continuous_snd) hkM hgk
    hcl hclS hclt (O₁ := Prod.snd ⁻¹' Ioo m M) (isOpen_Ioo.preimage continuous_snd) ?_
    (O₂ := f ⁻¹' Ioo m M) (isOpen_Ioo.preimage hf.continuous) ?_ ?_ ?_
    (contDiff_pair contDiff_const hf) (Torus.contDiff_lineFun contDiff_const) ?_
    (K₁ := Prod.snd ⁻¹' Icc (I.left 1 0) (I.right 1 0)) (isClosed_Icc.preimage continuous_snd)
    (fun z hz => ⟨hm'.trans_le hz.1, hz.2.trans_lt hM⟩) (fun z _ hz => ⟨(hz 1).1.le, (hz 1).2.le⟩)
    (K₂ := f ⁻¹' Icc (I.left 1 0) (I.right 1 0)) (isClosed_Icc.preimage hf.continuous)
    (fun v hv => ⟨hm'.trans_le hv.1, hv.2.trans_lt hM⟩) (fun v _ hv => ⟨(hv 1).1.le, (hv 1).2.le⟩)
    h (hb.fits N' rfl contDiff_const)).symm
  · exact fun z hz =>
      Prod.ext rfl (by simp only [cl, id]; rw [min_eq_right hz.2.2.le, max_eq_right hz.2.1.le])
  · intro z hz
    refine ⟨hN ▸ mem_univ _, ?_⟩
    show f (Ψ z) ∈ Ioo m M
    rw [(hfΨ z hz.1.1 (hsub hz.2)).1]
    exact hz.2
  · intro v hv
    obtain ⟨h1, h2, -⟩ := hfΦ v (hsub hv.2)
    exact ⟨⟨h1, mem_univ _⟩, by show (Φ v).2 ∈ Ioo m M; rw [h2]; exact hv.2⟩
  · exact fun v hv => (hfΦ v (hsub hv.2)).2.2
  · intro z hz
    show ![c, f (Ψ z)] = Torus.lineFun (fun _ => c) z
    rw [(hfΨ z hz.1.1 (hsub hz.2)).1]
    rfl

end StructuredSubset

end HigherBord
