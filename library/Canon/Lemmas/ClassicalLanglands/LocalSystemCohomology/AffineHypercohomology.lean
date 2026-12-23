import Canon.Lemmas.LanglandsSpectral.LS.TwoChartHypercohomology

/-!
# Hypercohomology of a two-term complex on an affine scheme

Let `D : E ⟶ M` be a map of sheaves on an affine scheme that split on affine opens, such as
quasi-coherent ones.  The hypercohomology of the complex `E ⟶ M` in degrees `0` and `1` is the
kernel and the cokernel of `D` on global sections, and vanishes in all other degrees.

## Main results

* `LocalSystemCohomology.nonempty_hypercohomology_one_equiv`: degree one.
* `LocalSystemCohomology.subsingleton_hypercohomology`: nothing outside degrees zero and one.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry ClassicalLanglands
open LanglandsSpectral (chartDiff chartDiff_apply chartFirst chartSecond twoChartMap
  doubleHypercohomology)

universe u

namespace LocalSystemCohomology

variable {R : Type u} [CommRing R] {Y : Scheme.{u}}
  {E M : TopCat.Sheaf (ModuleCat.{u} R) Y.toTopCat} (D : E ⟶ M)

/-- Restriction from the whole space to itself met with itself is bijective. -/
theorem bijective_restriction (F : TopCat.Sheaf (ModuleCat.{u} R) Y.toTopCat)
    (i : (⊤ : Y.Opens) ⊓ ⊤ ⟶ ⊤) : Function.Bijective (F.obj.map i.op) := by
  have : IsIso i := ⟨homOfLE (le_inf le_rfl le_rfl), rfl, rfl⟩
  exact ConcreteCategory.bijective_of_isIso (F.obj.map i.op)

/-- The difference of two global sections, seen on the intersection of two copies of the space. -/
theorem chartDiff_top (F : TopCat.Sheaf (ModuleCat.{u} R) Y.toTopCat)
    (a b : F.obj.obj (op (⊤ : Y.Opens))) :
    chartDiff ⊤ ⊤ F (a, b) = F.obj.map (homOfLE (inf_le_left : (⊤ : Y.Opens) ⊓ ⊤ ≤ ⊤)).op (a - b) :=
  (chartDiff_apply ⊤ ⊤ F a b).trans (map_sub (F.obj.map _).hom a b).symm

variable [IsAffine Y] (hE : SplitsOnAffines (𝟙 Y) (TwoChart.underlying E))
  (hM : SplitsOnAffines (𝟙 Y) (TwoChart.underlying M))
  (hD : CochainComplex.IsStrictlyGE
    (HomologicalComplex.double D (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0)

include hE hM

omit [IsAffine Y] hE hM in
/-- The second map of the complex of two copies of the space. -/
theorem chartSecond_top (e : E.obj.obj (op ((⊤ : Y.Opens) ⊓ ⊤)))
    (a b : M.obj.obj (op (⊤ : Y.Opens))) :
    chartSecond D ⊤ ⊤ (e, (a, b)) = D.hom.app (op (⊤ ⊓ ⊤)) e -
      M.obj.map (homOfLE (inf_le_left : (⊤ : Y.Opens) ⊓ ⊤ ≤ ⊤)).op (a - b) := by
  rw [← chartDiff_top]
  exact (sub_eq_add_neg _ _).symm

/-- **In degree one the hypercohomology is the cokernel on global sections.** -/
theorem nonempty_hypercohomology_one_equiv :
    Nonempty (doubleHypercohomology D hD 1 ≃ₗ[R]
      (M.obj.obj (op (⊤ : Y.Opens)) : Type u) ⧸ LinearMap.range (D.hom.app (op ⊤)).hom) := by
  obtain ⟨e⟩ := LanglandsSpectral.nonempty_hypercohomology_one_equiv_chart D
    (isAffineOpen_top Y) (isAffineOpen_top Y) (fun _ => .inl trivial)
    (fun U V hU hV => hU.inf hV) hE hM hD
  let i : (⊤ : Y.Opens) ⊓ ⊤ ⟶ ⊤ := homOfLE inf_le_left
  let K := LinearMap.ker (chartSecond D ⊤ ⊤)
  let q : K →ₗ[R] (M.obj.obj (op (⊤ : Y.Opens)) : Type u) ⧸
      LinearMap.range (D.hom.app (op (⊤ : Y.Opens))).hom :=
    (LinearMap.range (D.hom.app (op (⊤ : Y.Opens))).hom).mkQ ∘ₗ
      (LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _) ∘ₗ K.subtype
  have hsurj : Function.Surjective q := fun m => by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    refine ⟨⟨(0, (m, m)), LinearMap.mem_ker.2 ((chartSecond_top D _ _ _).trans ?_)⟩, rfl⟩
    rw [sub_self, map_zero, map_zero, sub_zero]
  have hker : LinearMap.ker q = (LinearMap.range (chartFirst D ⊤ ⊤)).comap K.subtype := by
    ext ⟨⟨e, a, b⟩, hv⟩
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨s, hs⟩ => ?_, fun ⟨⟨s, t⟩, hst⟩ =>
      ⟨s, congrArg (fun w => w.2.1) hst⟩⟩
    obtain ⟨u, rfl⟩ := (bijective_restriction E i).2 e
    have hu : D.hom.app (op ⊤) u = a - b := (bijective_restriction M i).1
      ((ConcreteCategory.congr_hom (D.hom.naturality i.op) u).symm.trans
        (sub_eq_zero.1 ((chartSecond_top D _ a b).symm.trans (LinearMap.mem_ker.1 hv))))
    refine ⟨(s, s - u), Prod.ext ((chartDiff_top E s (s - u)).trans ?_) (Prod.ext hs ?_)⟩
    · exact congrArg (E.obj.map i.op).hom (sub_sub_cancel s u)
    · exact (map_sub (D.hom.app (op ⊤)).hom s u).trans
        ((congrArg₂ (· - ·) hs hu).trans (sub_sub_cancel a b))
  exact ⟨e.trans ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective q hsurj))⟩

/-- **Outside degrees zero and one there is no hypercohomology.** -/
theorem subsingleton_hypercohomology {n : ℤ} (hn : n < 0 ∨ 1 < n) :
    Subsingleton (doubleHypercohomology D hD n) := by
  obtain rfl | hn : n = 2 ∨ (n < 0 ∨ 2 < n) := by omega
  · obtain ⟨e⟩ := LanglandsSpectral.nonempty_hypercohomology_two_equiv_chart D
      (isAffineOpen_top Y) (isAffineOpen_top Y) (fun _ => .inl trivial)
      (fun U V hU hV => hU.inf hV) hE hM hD
    refine @Equiv.subsingleton _ _ e.toEquiv (Submodule.Quotient.subsingleton_iff.2
      (LinearMap.range_eq_top.2 fun m => ?_))
    obtain ⟨b, rfl⟩ := (bijective_restriction M (homOfLE inf_le_left)).2 m
    refine ⟨(0, (0, b)), (chartSecond_top D 0 0 b).trans ?_⟩
    rw [map_zero, zero_sub, zero_sub, map_neg, neg_neg]
  · exact LanglandsSpectral.subsingleton_hypercohomology_chart D
      (isAffineOpen_top Y) (isAffineOpen_top Y) (fun _ => .inl trivial)
      (fun U V hU hV => hU.inf hV) hE hM hD hn

end LocalSystemCohomology
