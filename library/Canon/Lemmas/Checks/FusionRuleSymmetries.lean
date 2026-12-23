import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.HasFusionRules
import Mathlib.Data.Matrix.Mul

/-!
# The symmetries of the fusion rules of a braided fusion category

For a braided fusion category with the fusion rules `N` on a label set, passing to the dual object
is an involution `i ↦ i*` of the labels, and
`N i j l = N j i l = N i l* j* = N i* j* l*`, while `N i j 0` is `1` for `i = j*` and `0` otherwise
(`exists_dual`). The fusion matrices, with the entries `(N_i) l j = N i j l`, commute with each
other and with their transposes (`commute_fusionMatrix`).
-/

universe t w v u

namespace Checks.FusionRuleSymmetries

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {ι : Type t} [Zero ι] {N : ι → ι → ι → ℕ}
  {L : ι → C}

omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of a label is the chosen representative of its class, up to isomorphism. -/
theorem nonempty_out_iso (h : RealisesFusionRules k N L) (i : ι) :
    Nonempty ((h.simpleClassEquiv i).out ≅ L i) :=
  @SimpleClass.nonempty_out_mk_iso C _ _ (L i) (h.simple i)

omit [IsAlgClosed k] [IsFusion k C] in
/-- The multiplicities, read on the chosen representatives of the classes of simple objects. -/
theorem fusionCoeff_out (h : RealisesFusionRules k N L) (i j l : ι) :
    fusionCoeff k (h.simpleClassEquiv i).out (h.simpleClassEquiv j).out
      (h.simpleClassEquiv l).out = N i j l := by
  obtain ⟨e⟩ := nonempty_out_iso h i
  obtain ⟨f⟩ := nonempty_out_iso h j
  obtain ⟨g⟩ := nonempty_out_iso h l
  rw [fusionCoeff_congr k e f g, h.fusionCoeff_eq]

/-- Passing to the dual object is an involution of the labels with the symmetries of the fusion
rules of a braided fusion category. -/
theorem exists_dual [BraidedCategory C] [DecidableEq ι] (h : HasFusionRules k N L) :
    ∃ d : ι → ι, (∀ i, Nonempty (ExactPairing (L i) (L (d i)))) ∧ (∀ i, d (d i) = i) ∧
      ∀ i j l, N i j l = N j i l ∧ N i j l = N i (d l) (d j) ∧ N i j l = N (d i) (d j) (d l) ∧
        N i j 0 = if i = d j then 1 else 0 := by
  classical
  let e := h.simpleClassEquiv
  have hs := fun (X : C) (hX : Simple X) (f : X ⟶ X) =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  let d (i : ι) : ι := e.symm (SimpleClass.dual k (e i))
  have hd (i : ι) : e (d i) = SimpleClass.dual k (e i) := e.apply_symm_apply _
  have hdd (i : ι) : d (d i) = i := by
    rw [← e.injective.eq_iff, hd, hd, SimpleClass.dual_dual_of_split k hs]
  have hf (i j l : ι) : N (d i) l j = N i j l := by
    rw [← fusionCoeff_out h, ← fusionCoeff_out h]
    change fusionCoeff k (e (d i)).out (e l).out (e j).out = _
    rw [hd]
    exact SimpleClass.fusionCoeff_frobenius_of_split k hs _ _ _
  have hc (i j l : ι) : N i j l = N j i l := h.comm i j l
  have h2 (i j l : ι) : N i j l = N i (d l) (d j) := by
    rw [hc i (d l), hf, hc l, hf, hc]
  refine ⟨d, fun i => ?_, hdd, fun i j l => ⟨hc i j l, h2 i j l, ?_, ?_⟩⟩
  · let := IsMultitensor.rigidCategory k C
    obtain ⟨f⟩ := nonempty_out_iso h i
    obtain ⟨g⟩ := nonempty_out_iso h (d i)
    obtain ⟨u⟩ := SimpleClass.nonempty_dual_out_iso k (e i) ((e i).out)ᘁ
    exact ⟨exactPairingCongr f.symm (g.symm ≪≫ eqToIso (congrArg (fun a => a.out) (hd i)) ≪≫ u)⟩
  · rw [h2 i j l, hf]
  · have h0 : e 0 = SimpleClass.unit k C := by
      obtain ⟨f⟩ := nonempty_out_iso h 0
      obtain ⟨g⟩ := h.unit_iso
      obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
      exact SimpleClass.eq_of_nonempty_out_iso ⟨f ≪≫ g ≪≫ u.symm⟩
    rw [← fusionCoeff_out h]
    change fusionCoeff k (e i).out (e j).out (e 0).out = _
    rw [h0, SimpleClass.fusionCoeff_unit_of_split k hs]
    refine if_congr ?_ rfl rfl
    rw [← hd, e.injective.eq_iff]
    exact ⟨fun hj => by rw [hj, hdd], fun hi => by rw [hi, hdd]⟩

/-- The fusion matrix of the label `i`, with the entry `N i j l` in the row `l` and the column
`j`. -/
def fusionMatrix (N : ι → ι → ι → ℕ) (i : ι) : Matrix ι ι ℕ := Matrix.of fun l j => N i j l

/-- The fusion matrices of a braided fusion category commute with each other and are normal. -/
theorem commute_fusionMatrix [BraidedCategory C] [Fintype ι] (h : HasFusionRules k N L) :
    (∀ i j, fusionMatrix N i * fusionMatrix N j = fusionMatrix N j * fusionMatrix N i) ∧
      ∀ i, fusionMatrix N i * (fusionMatrix N i).transpose =
        (fusionMatrix N i).transpose * fusionMatrix N i := by
  classical
  have hcomm (i j : ι) :
      fusionMatrix N i * fusionMatrix N j = fusionMatrix N j * fusionMatrix N i := by
    let e := h.simpleClassEquiv
    let _ : Fintype (SimpleClass C) := Fintype.ofEquiv ι e
    have hs := fun (X : C) (hX : Simple X) (f : X ⟶ X) =>
      IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
    have ha (a b c m : ι) : ∑ u, N a b u * N u c m = ∑ u, N b c u * N a u m := by
      simp only [← fusionCoeff_out h]
      exact (e.sum_comp fun u => fusionCoeff k (e a).out (e b).out u.out *
          fusionCoeff k u.out (e c).out (e m).out).trans
        ((SimpleClass.fusionCoeff_assoc_of_split k hs _ _ _ _).trans
          (e.sum_comp fun u => fusionCoeff k (e b).out (e c).out u.out *
            fusionCoeff k (e a).out u.out (e m).out).symm)
    ext m l
    simp only [fusionMatrix, Matrix.mul_apply, Matrix.of_apply]
    have h1 : ∑ u, N i u m * N j l u = ∑ u, N i j u * N u l m := by
      rw [ha]
      exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    have h2 : ∑ u, N j u m * N i l u = ∑ u, N j i u * N u l m := by
      rw [ha]
      exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    rw [h1, h2]
    exact Finset.sum_congr rfl fun u _ => by rw [h.comm i j u]
  refine ⟨hcomm, fun i => ?_⟩
  obtain ⟨d, -, -, hN⟩ := exists_dual h
  have ht : (fusionMatrix N i).transpose = fusionMatrix N (d i) := by
    ext l j
    rw [Matrix.transpose_apply, fusionMatrix, fusionMatrix, Matrix.of_apply, Matrix.of_apply,
      (hN i l j).2.2.1, (hN (d i) j l).2.1]
  rw [ht]
  exact hcomm i (d i)

end Checks.FusionRuleSymmetries
