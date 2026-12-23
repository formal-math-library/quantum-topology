/-
The maps of skein modules given by an embedding and a fixed link, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.GermMap
import Canon.Bridge.Proofs.Skein.Union
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.Functoriality
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# An embedding and a link outside it

An embedding `j` and a link `K` outside its range send a link `L` to `j L ⊔ K`.  When homomorphisms
from the skein modules of the other part of the library to ours send links to their thickenings, this map
becomes `Skein.SkeinModule.unionRight j U` for one thickening `U` of `K`, which may be chosen in
any open set around `K`.

## Main results

* `Skein.OtherBridge.germClass_scale`: the class of a germ does not change when the width of each
  band is scaled by a positive factor.
* `Skein.OtherBridge.exists_unionRight_mk_eq_of_hom`, `exists_unionRight_eq_of_hom`: the
  comparison of the two maps, on links and on the modules.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- A germ stays a germ when the width of each band is scaled by a non-zero factor of its own. -/
theorem isBandGerm_scale {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) : IsBandGerm I fun i (p : ℝ × ℝ) => b i (p.1, a i * p.2) := by
  have key : (fun i (p : ℝ × ℝ) => b i (p.1, a i * p.2)) = fun i => thinBand (a i) b i :=
    funext fun i => funext fun ⟨s, t⟩ => (thinBand_apply _ _ _ _ _).symm
  rw [key]
  refine ⟨fun i => (IsBandGerm.thinBand hb (ha i)).1 i,
    fun i s t => (IsBandGerm.thinBand hb (ha i)).2.1 i s t,
    fun i s => (IsBandGerm.thinBand hb (ha i)).2.2.1 i s,
    fun i j s s' h => ?_, fun i s => (IsBandGerm.thinBand hb (ha i)).2.2.2.2 i s⟩
  simp only [thinBand_apply, mul_zero] at h
  exact hb.2.2.2.1 i j s s' h

omit [FiniteDimensional ℝ E] in
/-- Scaling the width of each band of a germ by a positive factor does not change its class. -/
theorem germClass_scale {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    germClass (I := I) (fun i (p : ℝ × ℝ) => b i (p.1, a i * p.2)) = germClass b := by
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hpos : ∀ u i, 0 < (1 - σ u) + σ u * a i := fun u i => by
    rcases (Real.smoothTransition.le_one u).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (by simpa [σ] using h)
        (mul_nonneg (Real.smoothTransition.nonneg u) (ha i).le)
    · simpa [σ, h] using ha i
  have key := germClass_eq_of_family (I := I)
    (Φ := fun u i (p : ℝ × ℝ) => b i (p.1, ((1 - σ u) + σ u * a i) * p.2))
    (fun i => (hb.1 i).comp (ContDiff.contMDiff (by fun_prop)))
    fun u _ => isBandGerm_scale hb fun i => (hpos u i).ne'
  simpa [σ] using key.symm

variable [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- A homomorphism that thickens the links of the target carries the union of the image of a
framed link and a fixed link `K` to that of a thickening of the link and one fixed thickening of
`K`, which may be taken in any open set holding `K`. -/
theorem exists_unionRight_mk_eq_of_hom
    (Ψ : Canon.SkeinModule o'.toOther R A →ₗ[R] SkeinModule o' R A)
    (hΨ : ∀ L K, linkClass L = Quotient.mk (FramedLink.isotopySetoid J N) K →
      Ψ (Canon.SkeinModule.mk o'.toOther R A L) = SkeinModule.mk o' R A K)
    {j : M → N} (hj : ContMDiff I J ∞ j) (hinj : Injective j)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther j)
    (K : Canon.FramedLink J N) (hK : Disjoint K.image (range j))
    {U : Set N} (hU : IsOpen U) (hKU : K.image ⊆ U) (hUj : Disjoint (range j) U) :
    ∃ U' : FramedLink J N, Disjoint (range j) (U' : Set N) ∧
      ∀ L V, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) V →
        Ψ (Canon.SkeinModule.unionMap R A hj hinj ho K hK (Canon.SkeinModule.mk o.toOther R A L)) =
          SkeinModule.unionRight o o' R A j U' (SkeinModule.mk o R A V) := by
  have ho' : o.Preserves o' j := (o.preserves_toOther_iff o' j).1 ho
  obtain ⟨c, hc⟩ := exists_isGermOf (L := K) fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hc.1
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hc.1.1 i).continuous) hc.1.2.1 hU
    (fun i s => hKU (by rw [hc.core]; exact K.proj_band_mem_image i s))
  set w := min ε δ
  have hw : 0 < w := lt_min hε hδ
  have hwfam := hthin w hw (min_le_left _ _)
  let U' : FramedLink J N := ⟨bandSet (thinBand w c), _, _, hwfam, rfl⟩
  have hU' : Disjoint (range j) (U' : Set N) :=
    hUj.mono_right (hδU w hw (min_le_right _ _))
  refine ⟨U', hU', fun L V₀ hV₀ => ?_⟩
  obtain ⟨b, hb⟩ := exists_isGermOf (L := L) fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨η, hη, hbfam⟩ := exists_pos_forall_isBandFamily hb.1
  have hfam := hbfam η hη le_rfl
  let V : FramedLink I M := ⟨bandSet (thinBand η b), _, _, hfam, rfl⟩
  have hV : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) V :=
    (linkClass_eq_germClass hb).trans (germClass_eq hb.1 hη hfam V rfl)
  rw [SkeinModule.mk_eq_of_isotopic _ _ _ (Quotient.exact (hV₀.symm.trans hV)),
    SkeinModule.unionRight_mk hj hinj ho' hU', Canon.SkeinModule.unionMap_mk]
  refine hΨ _ _ ?_
  have hu := (hb.map hj hinj ho.injective_mfderiv).union hc
    (L.disjoint_image_map hj hinj ho.injective_mfderiv hK)
  rw [linkClass_eq_germClass hu]
  set a : Fin (L.numComponents + K.numComponents) → ℝ :=
    Fin.append (fun _ => η) fun _ => w with ha
  have hpos : ∀ i : Fin (L.numComponents + K.numComponents), 0 < a i := fun i => by
    induction i using Fin.addCases <;> simp [ha, hη, hw]
  rw [← germClass_scale hu.1 (a := a) hpos]
  have e : (fun (i : Fin (L.numComponents + K.numComponents)) (p : ℝ × ℝ) => Fin.append (fun i => j ∘ b i) c i (p.1, a i * p.2)) =
      Fin.append (fun i p => j (thinBand η b i p)) (thinBand w c) := by
    funext i ⟨s, t⟩
    induction i using Fin.addCases <;> simp [ha, thinBand_apply]
  refine (congrArg germClass e).trans ?_
  have hset : bandSet (fun i p => j (thinBand η b i p)) = j '' (V : Set M) :=
    bandSet_comp j (thinBand η b)
  have hd : Disjoint (bandSet fun i p => j (thinBand η b i p)) (bandSet (thinBand w c)) := by
    rw [hset]
    exact hU'.mono_left (image_subset_range _ _)
  refine germClass_eq_of_isBandFamily
    ((hfam.comp_of_preserves hj hinj ho').append hwfam hd) _ ?_
  rw [FramedLink.coe_map_union hj hinj ho' V hU', ← hset]
  exact (bandSet_append _ _).symm

/-- For homomorphisms of skein modules that thicken links, the map of an embedding with a link
outside it becomes that of the embedding with one thickening of the link, chosen in a given open
set which holds the link and misses the range of the embedding. -/
theorem exists_unionRight_eq_of_hom
    (Φ : Canon.SkeinModule o.toOther R A →ₗ[R] SkeinModule o R A)
    (hΦ : ∀ L K, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K →
      Φ (Canon.SkeinModule.mk o.toOther R A L) = SkeinModule.mk o R A K)
    (Ψ : Canon.SkeinModule o'.toOther R A →ₗ[R] SkeinModule o' R A)
    (hΨ : ∀ L K, linkClass L = Quotient.mk (FramedLink.isotopySetoid J N) K →
      Ψ (Canon.SkeinModule.mk o'.toOther R A L) = SkeinModule.mk o' R A K)
    {j : M → N} (hj : ContMDiff I J ∞ j) (hinj : Injective j)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther j)
    (K : Canon.FramedLink J N) (hK : Disjoint K.image (range j))
    {U : Set N} (hU : IsOpen U) (hKU : K.image ⊆ U) (hUj : Disjoint (range j) U) :
    ∃ U' : FramedLink J N, Disjoint (range j) (U' : Set N) ∧
      ∀ y, Ψ (Canon.SkeinModule.unionMap R A hj hinj ho K hK y) =
        SkeinModule.unionRight o o' R A j U' (Φ y) := by
  obtain ⟨U', hU', h⟩ := exists_unionRight_mk_eq_of_hom Ψ hΨ hj hinj ho K hK hU hKU hUj
  refine ⟨U', hU', fun y => ?_⟩
  induction y using Canon.SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r L =>
    obtain ⟨V, hV⟩ := Quotient.exists_rep (linkClass L)
    simp only [map_smul]
    rw [h L V hV.symm, hΦ L V hV.symm]

end Skein.OtherBridge
