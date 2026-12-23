import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.KashiwaraQuotient
import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulCoordinates
import Canon.Lemmas.RingTheory.Filtered.DualExtSequence

/-!
# The dual of the quotient by the coordinates of a slice

The extensions of `D ⧸ ∑ D yⱼ` by `D` vanish away from the codimension, and there they are the
quotient by the coordinates of the transposed slice. On the kernels the functoriality in the
quotient turns the left action of the operators of the slice into the right one.

## Main results

* `DifferentialFrame.Slice.subsingleton_dualExt_coordQuotient`
* `DifferentialFrame.Slice.coordDualEquiv`
* `DifferentialFrame.Slice.dualExtMap_ofKernel_coordTop`
-/

noncomputable section

universe u

open CategoryTheory Abelian FilteredAlgebra ClassicalLanglands.SixOperations MulOpposite
open Function

namespace ClassicalLanglands.SixOperations.RightQuotient

variable {D : Type u} [Ring D] {d : ℕ} (a : Fin d → D) (hc : ∀ i i', Commute (a i) (a i'))
  (ha : IsRightRegular a) (hM : IsLeftRegular a (ModuleCat.of D D))

/-- An endomorphism of the quotient by an element commuting with all `a i` takes the top class of
`1` to that of the element. -/
theorem hom_comp_topEquiv_one {β : D} (hβ : ∀ i, Commute β (a i))
    (g : ModuleCat.of D (D ⧸ leftIdeal a d) ⟶ ModuleCat.of D (D ⧸ leftIdeal a d))
    (hg : g.hom (Submodule.Quotient.mk 1) = Submodule.Quotient.mk β) :
    (Ext.mk₀ g).comp (topEquiv a hc ha hM (QuotientAddGroup.mk (1 : D))) (zero_add d) =
      topEquiv a hc ha hM (QuotientAddGroup.mk β) := by
  have hmem : ∀ j, leftIdeal a j ≤ (leftIdeal a j).comap (LinearMap.toSpanSingleton D D β) := by
    refine fun j => Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      ← (hβ l).eq]
    exact Submodule.smul_mem _ β (Submodule.subset_span ⟨l, hl, rfl⟩)
  let e : ∀ j, (tower a hc ha).obj j ⟶ (tower a hc ha).obj j := fun j =>
    ModuleCat.ofHom (Submodule.mapQ _ _ (LinearMap.toSpanSingleton D D β) (hmem j))
  obtain rfl : g = e d := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext_ring <|
    hg.trans (congrArg Submodule.Quotient.mk (one_mul β).symm)
  refine ((tower a hc ha).hom_topMap (ModuleCat.of D D) e
    (fun j => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x =>
      Eq.trans (b := (Submodule.Quotient.mk (x * β) : D ⧸ leftIdeal a (j + 1))) rfl rfl)
    (fun i j => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x =>
      congrArg Submodule.Quotient.mk (?_ : x * β * a i = x * a i * β)) d le_rfl
    ((homEquiv a hc ha (ModuleCat.of D D)).symm 1)).trans ?_
  · rw [mul_assoc, mul_assoc, (hβ i).eq]
  refine congrArg ((tower a hc ha).topMap (ModuleCat.of D D) d le_rfl) ?_
  refine (homEquiv a hc ha (ModuleCat.of D D)).eq_symm_apply.2 ?_
  refine (congrArg (((homEquiv a hc ha (ModuleCat.of D D)).symm (1 : D)).hom)
    (congrArg Submodule.Quotient.mk (one_mul β))).trans ?_
  exact mul_one β

end ClassicalLanglands.SixOperations.RightQuotient

namespace DifferentialFrame.Slice

variable {R D R₀ D₀ : Type u} [CommRing R] [Ring D] [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} (S : Φ.Slice Φ₀)

variable [IsNoetherianRing R] [Algebra ℚ R]

omit [IsNoetherianRing R] [Algebra ℚ R] in
theorem commute_coord (i j : Fin s) :
    Commute (Φ.coeff (S.coord i)) (Φ.coeff (S.coord j)) :=
  (Commute.all _ _).map Φ.coeff

include S in
theorem isRightRegular_coeff_coord :
    RightQuotient.IsRightRegular fun j => Φ.coeff (S.coord j) :=
  RightQuotient.isRightRegular_coeff Φ _ S.isRightRegular_coord

include S in
theorem isLeftRegular_coeff_coord :
    RightQuotient.IsLeftRegular (fun j => Φ.coeff (S.coord j)) (ModuleCat.of D D) :=
  RightQuotient.isLeftRegular_coeff Φ _ S.isRightRegular_coord

/-- The extensions of the quotient by the coordinates vanish away from the codimension. -/
theorem subsingleton_dualExt_coordQuotient {q : ℕ} (hq : q ≠ s) :
    Subsingleton (DualExt.{u} (ModuleCat.of D S.CoordQuotient) q) :=
  subsingleton_of_forall_eq 0 fun x => RightQuotient.ext_eq_zero _ S.commute_coord
    S.isRightRegular_coeff_coord S.isLeftRegular_coeff_coord hq x

/-- The class of an operator in the extensions of degree `s`. -/
def topClass (P : D) : DualExt.{u} (ModuleCat.of D S.CoordQuotient) s :=
  RightQuotient.topEquiv _ S.commute_coord S.isRightRegular_coeff_coord
    S.isLeftRegular_coeff_coord (QuotientAddGroup.mk P)

theorem op_smul_topClass_one (P : D) : MulOpposite.op P • S.topClass 1 = S.topClass P :=
  (RightQuotient.topEquiv_natural _ S.commute_coord S.isRightRegular_coeff_coord
    (rightScalar (MulOpposite.op P))
    S.isLeftRegular_coeff_coord S.isLeftRegular_coeff_coord _).trans
    (congrArg S.topClass (one_mul P))

theorem topClass_eq_zero_iff (P : D) : S.topClass P = 0 ↔
    MulOpposite.op P ∈ RightQuotient.leftIdeal (fun j => Φ.transpose.coeff (S.coord j)) s := by
  have h : S.topClass P = 0 ↔
      P ∈ RightQuotient.imageSpan (fun j => Φ.coeff (S.coord j)) (ModuleCat.of D D) s :=
    (EmbeddingLike.map_eq_zero_iff (f := RightQuotient.topEquiv _ S.commute_coord
      S.isRightRegular_coeff_coord S.isLeftRegular_coeff_coord)).trans
      (QuotientAddGroup.eq_zero_iff P)
  rw [h]
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · refine (iSup_le fun l => ?_ :
      RightQuotient.imageSpan (fun j => Φ.coeff (S.coord j)) (ModuleCat.of D D) s ≤
        (RightQuotient.leftIdeal (fun j => Φ.transpose.coeff (S.coord j)) s).toAddSubgroup.comap
          (opAddEquiv : D ≃+ Dᵐᵒᵖ).toAddMonoidHom) hP
    rintro _ ⟨Q, rfl⟩
    show MulOpposite.op (Q : D) • Φ.transpose.coeff (S.coord l.1) ∈
      RightQuotient.leftIdeal (fun j => Φ.transpose.coeff (S.coord j)) s
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l.1, l.2, rfl⟩)
  · have key : ∀ x ∈ RightQuotient.leftIdeal (fun j => Φ.transpose.coeff (S.coord j)) s,
        unop x ∈ RightQuotient.imageSpan (fun j => Φ.coeff (S.coord j)) (ModuleCat.of D D) s := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        exact AddSubgroup.mem_iSup_of_mem (ι := {i : Fin s // i.1 < s}) ⟨l, hl⟩
          ⟨(1 : D), mul_one (Φ.coeff (S.coord l))⟩
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul c x _ hx =>
        show unop x * unop c ∈ _
        exact RightQuotient.imageSpan_map (fun j => Φ.coeff (S.coord j)) (rightScalar c) s hx
    exact key _ hP

omit [IsNoetherianRing R] [Algebra ℚ R] in
theorem isTorsion_transposeCoordQuotient : S.transpose.IsTorsion S.transpose.CoordQuotient :=
  S.transpose.isTorsion_quotient

/-- The top extensions of the quotient by the coordinates are the quotient by the coordinates of
the transposed slice. -/
def coordDualEquiv : S.transpose.CoordQuotient ≃ₗ[Dᵐᵒᵖ]
    DualExt.{u} (ModuleCat.of D S.CoordQuotient) s :=
  let T := LinearMap.toSpanSingleton Dᵐᵒᵖ _ (S.topClass 1)
  have hker : RightQuotient.leftIdeal (fun j => Φ.transpose.coeff (S.coord j)) s =
      LinearMap.ker T :=
    Submodule.ext fun x => by
      obtain ⟨P, rfl⟩ := op_surjective x
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, op_smul_topClass_one,
        S.topClass_eq_zero_iff]
  LinearEquiv.ofBijective
    ((RightQuotient.leftIdeal (fun j => Φ.transpose.coeff (S.coord j)) s).liftQ T hker.le)
    ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker.ge), fun x => by
      obtain ⟨z, rfl⟩ := (RightQuotient.topEquiv _ S.commute_coord S.isRightRegular_coeff_coord
        S.isLeftRegular_coeff_coord).surjective x
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact ⟨Submodule.Quotient.mk (MulOpposite.op P), S.op_smul_topClass_one P⟩⟩

theorem isTorsion_dualExt_coordQuotient :
    S.transpose.IsTorsion (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s) :=
  S.transpose.isTorsion_of_surjective (f := S.coordDualEquiv.toLinearMap)
    S.coordDualEquiv.surjective S.isTorsion_transposeCoordQuotient

/-- The generator of the kernel of the top extensions. -/
def coordTop : S.transpose.kernel (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s) :=
  S.transpose.restrictHom S.coordDualEquiv.toLinearMap S.transpose.quotientGenerator

theorem coe_coordTop : (S.coordTop : DualExt.{u} (ModuleCat.of D S.CoordQuotient) s) =
    S.topClass 1 :=
  one_smul Dᵐᵒᵖ (S.topClass 1)

/-- The kernel of the top extensions is free on the generator. -/
theorem bijective_smul_coordTop : Bijective fun a : D₀ᵐᵒᵖ => a • S.coordTop := by
  have h : Bijective (S.transpose.restrictHom S.coordDualEquiv.toLinearMap) :=
    ⟨S.transpose.restrictHom_injective S.coordDualEquiv.injective,
      S.transpose.restrictHom_surjective S.isTorsion_transposeCoordQuotient
        S.coordDualEquiv.surjective⟩
  convert h.comp S.transpose.bijective_smul_quotientGenerator using 1
  funext a
  exact (map_smul (S.transpose.restrictHom S.coordDualEquiv.toLinearMap) a _).symm

/-- The coordinate of an element of the kernel of the top extensions on the generator. -/
def topCoordinate :
    S.transpose.kernel (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s) ≃ₗ[D₀ᵐᵒᵖ] D₀ :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton D₀ᵐᵒᵖ _ S.coordTop)
    S.bijective_smul_coordTop).symm.trans
    { (opAddEquiv : D₀ ≃+ D₀ᵐᵒᵖ).symm with map_smul' := fun _ _ => rfl }

theorem op_topCoordinate_smul
    (x : S.transpose.kernel (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s)) :
    MulOpposite.op (S.topCoordinate x) • S.coordTop = x :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton D₀ᵐᵒᵖ _ S.coordTop)
    S.bijective_smul_coordTop).apply_symm_apply x

theorem topCoordinate_smul_coordTop (a : D₀) :
    S.topCoordinate (MulOpposite.op a • S.coordTop) = a :=
  congrArg unop ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton D₀ᵐᵒᵖ _ S.coordTop)
    S.bijective_smul_coordTop).symm_apply_apply (MulOpposite.op a))

theorem coe_op_coeff_smul_coordTop (f : R) :
    ((MulOpposite.op (Φ₀.coeff (S.proj f)) • S.coordTop :
        S.transpose.kernel (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s)) :
      DualExt.{u} (ModuleCat.of D S.CoordQuotient) s) = S.topClass (Φ.coeff f) := by
  refine (S.transpose.coe_coeff_smul f S.coordTop).trans ?_
  rw [coe_coordTop]
  exact S.op_smul_topClass_one _

theorem coe_op_op_smul_coordTop (i : Fin r) :
    ((MulOpposite.op (Φ₀.op i) • S.coordTop :
        S.transpose.kernel (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s)) :
      DualExt.{u} (ModuleCat.of D S.CoordQuotient) s) =
        S.topClass (Φ.op (Fin.castAdd s i)) := by
  have h₀ : MulOpposite.op (Φ₀.op i) = -Φ₀.transpose.op i :=
    (neg_neg (MulOpposite.op (Φ₀.op i))).symm
  rw [h₀, neg_smul, AddSubgroup.coe_neg, S.transpose.coe_op_smul, coe_coordTop, ← neg_smul,
    ← S.op_smul_topClass_one (Φ.op (Fin.castAdd s i))]
  congr 1
  exact neg_neg (MulOpposite.op (Φ.op (Fin.castAdd s i)))

omit [IsNoetherianRing R] [Algebra ℚ R] in
/-- Endomorphisms of the quotient compose as the operators of the slice multiply. -/
theorem ofHom_ofKernel_mul (b a : D₀) :
    ModuleCat.ofHom (S.ofKernel ((b * a) • S.quotientGenerator)) =
      ModuleCat.ofHom (S.ofKernel (b • S.quotientGenerator)) ≫
        ModuleCat.ofHom (S.ofKernel (a • S.quotientGenerator)) :=
  (congrArg (fun u => ModuleCat.ofHom (S.ofKernel u)) (mul_smul b a S.quotientGenerator)).trans
    (congrArg ModuleCat.ofHom (S.ofKernel_smul b (a • S.quotientGenerator)))

/-- An endomorphism of the quotient given by an operator commuting with the coordinates takes
the generator to the class of that operator. -/
theorem dualExtMap_ofKernel_topClass_one {β : D} {b : D₀}
    (hcomm : ∀ j, Commute β (Φ.coeff (S.coord j)))
    (hb : ((b • S.quotientGenerator : S.kernel S.CoordQuotient) : S.CoordQuotient) =
      Submodule.Quotient.mk β) :
    dualExtMap.{u} (ModuleCat.ofHom (S.ofKernel (b • S.quotientGenerator))) s (S.topClass 1) =
      S.topClass β :=
  RightQuotient.hom_comp_topEquiv_one (fun j => Φ.coeff (S.coord j)) S.commute_coord
    S.isRightRegular_coeff_coord S.isLeftRegular_coeff_coord hcomm
    (ModuleCat.ofHom (S.ofKernel (b • S.quotientGenerator))) ((S.ofKernel_quotientGenerator _).trans hb)

/-- **Left and right on the kernels.** Acting on the quotient by an operator of the slice acts on
the top extensions by the same operator on the right. -/
theorem dualExtMap_ofKernel_coordTop (a : D₀) :
    S.transpose.restrictHom
        (dualExtMap.{u} (ModuleCat.ofHom (S.ofKernel (a • S.quotientGenerator))) s) S.coordTop =
      MulOpposite.op a • S.coordTop := by
  refine Subtype.ext ?_
  rw [coe_restrictHom, coe_coordTop]
  let F : D₀ →+ DualExt.{u} (ModuleCat.of D S.CoordQuotient) s := AddMonoidHom.mk'
    (fun a => dualExtMap (ModuleCat.ofHom (S.ofKernel (a • S.quotientGenerator))) s (S.topClass 1))
    fun a b => by
      rw [add_smul, ofKernel_add, ModuleCat.ofHom_add]
      exact dualExtMap_add _ _ _
  let G : D₀ →+ DualExt.{u} (ModuleCat.of D S.CoordQuotient) s := AddMonoidHom.mk'
    (fun a => ((MulOpposite.op a • S.coordTop :
      S.transpose.kernel (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s)) :
        DualExt.{u} (ModuleCat.of D S.CoordQuotient) s))
    fun a b => by rw [MulOpposite.op_add, add_smul, AddSubgroup.coe_add]
  have hmul : ∀ b a, F a = G a → F b = G b → F (b * a) = G (b * a) := fun b a ha hb => by
    let g := dualExtMap.{u} (ModuleCat.ofHom (S.ofKernel (b • S.quotientGenerator))) s
    have h₁ : F (b * a) = g (G a) := by
      rw [← ha]
      show dualExtMap _ s _ = _
      rw [ofHom_ofKernel_mul, dualExtMap_comp]
      rfl
    have h₂ : S.transpose.restrictHom g S.coordTop = MulOpposite.op b • S.coordTop :=
      Subtype.ext ((S.transpose.coe_restrictHom g S.coordTop).trans
        ((congrArg g S.coe_coordTop).trans hb))
    rw [h₁]
    show g ((MulOpposite.op a • S.coordTop :
      S.transpose.kernel (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s)) :
        DualExt.{u} (ModuleCat.of D S.CoordQuotient) s) = _
    rw [← S.transpose.coe_restrictHom g, map_smul, h₂, ← mul_smul, ← MulOpposite.op_mul]
    rfl
  let A : AddSubgroup D₀ := F.eqLocus G
  have h1 : (1 : D₀) ∈ A := by
    show dualExtMap _ s _ = _
    refine (S.dualExtMap_ofKernel_topClass_one (fun j => Commute.one_left _) ?_).trans ?_
    · rw [one_smul, coe_quotientGenerator]
    · show _ = ((MulOpposite.op (1 : D₀) • S.coordTop :
        S.transpose.kernel (DualExt.{u} (ModuleCat.of D S.CoordQuotient) s)) :
          DualExt.{u} (ModuleCat.of D S.CoordQuotient) s)
      rw [MulOpposite.op_one, one_smul, coe_coordTop]
  have hA := Φ₀.smul_mem_of_forall (N := A) (fun f₀ a ha => ?_) (fun i a ha => ?_) a h1
  · rw [smul_eq_mul, mul_one] at hA
    exact hA
  · obtain ⟨f, rfl⟩ := S.proj_surjective f₀
    refine hmul _ a ha ?_
    show dualExtMap _ s _ = _
    refine (S.dualExtMap_ofKernel_topClass_one (β := Φ.coeff f)
      (fun j => (Commute.all _ _).map Φ.coeff) ?_).trans (S.coe_op_coeff_smul_coordTop f).symm
    rw [coe_coeff_smul, coe_quotientGenerator, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  · refine hmul _ a ha ?_
    show dualExtMap _ s _ = _
    refine (S.dualExtMap_ofKernel_topClass_one (β := Φ.op (Fin.castAdd s i))
      (fun j => S.op_castAdd_mul_coeff_coord i j) ?_).trans (S.coe_op_op_smul_coordTop i).symm
    rw [coe_op_smul, coe_quotientGenerator, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

end DifferentialFrame.Slice

end
