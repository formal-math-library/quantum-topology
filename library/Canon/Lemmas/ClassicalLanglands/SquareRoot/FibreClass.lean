/-
Line bundles on the fibre of `Bun_B → Bun_T` that come from `Bun_T`.
-/
import Canon.ClassicalLanglands.BunDeformation
import Canon.ClassicalLanglands.SquareRootDet
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Stack.Fibred
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.Restriction

/-!
# The fibre of `Bun_B → Bun_T` maps to a point of `Bun_T`

The `T`-bundle of an object of the fibre at `F` is, uniquely and naturally, the inverse image of
`F`: the torsor induced from the `B`-bundle has one equivariant map to `F` compatible with the map
of the `B`-bundle. So the inverse image to the fibre of a line bundle on `Bun_T` is constant.

## Main results

* `HopfAlgebra.BorelTorus.BunFibreInduced.exists_natural_toPoint`.
* `HopfAlgebra.BorelTorus.pullback_class_fibre_eq_constClass`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands
open scoped MonObj

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} (hG : IsReductive k H) (F : SchemeTorsor P.torusGroup C)

include hG in
/-- The objects of the fibre at `F` map naturally to the point of `Bun_T` given by `F`. -/
theorem BunFibreInduced.exists_natural_toPoint :
    ∃ t : ∀ z : BunFibreInduced P F,
        (CategoricalPullback.π₁ _ _ ⋙ BunInduced.toBunTorus).obj z ⟶ Bun.ofTorsor F,
      ∀ {z w : BunFibreInduced P F} (f : z ⟶ w),
        (CategoricalPullback.π₁ _ _ ⋙ BunInduced.toBunTorus).map f ≫ t w = t z := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  have hiff {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
      {E : SchemeTorsor P.borelGroup Y'} {G : SchemeTorsor P.torusGroup Y} {h : E.tot ⟶ G.tot} :=
    inducesTorusTorsor_iff (q := q) (E := E) (F := G) (h := h) hinj hr
  let h (z : BunFibreInduced P F) : z.fst.bundle.torsor.tot ⟶ F.tot :=
    z.iso.hom.map.hom ≫ z.snd.toFixed
  have hh (z : BunFibreInduced P F) :
      InducesTorusTorsor (fst C z.fst.bundle.base) z.fst.bundle.torsor F (h z) := by
    have := z.snd.induces.precomp z.iso.hom.map
    exact (congrArg (fun q ↦ InducesTorusTorsor q z.fst.bundle.torsor F (h z))
      (whiskerLeft_fst C z.iso.hom.base)).mp this
  have ht (z : BunFibreInduced P F) :
      z.fst.toTorus ≫ z.fst.torusTorsor.proj = z.fst.bundle.torsor.proj :=
    z.fst.inducesTorus.comp_proj.trans (Category.comp_id _)
  choose θ hθ hθu using fun z : BunFibreInduced P F ↦
    SchemeTorsor.existsUnique_induced_desc _ z.fst.toTorus (ht z)
      (hiff.1 z.fst.inducesTorus).2 (h z) (hh z).comp_proj (hiff.1 (hh z)).2
  -- the maps to the point
  let toPoint (z : BunFibreInduced P F) : z.fst.bundle.base ⟶ pointBase k :=
    Over.mkIdTerminal.from _
  let ψ (z : BunFibreInduced P F) :
      z.fst.torusTorsor.tot ⟶ (F.pullback (fst C (pointBase k))).tot :=
    (F.isPullback_pullbackFst (fst C (pointBase k))).lift (θ z)
      (z.fst.torusTorsor.proj ≫ C ◁ toPoint z)
      (by rw [(hθ z).2.1, Category.assoc, whiskerLeft_fst])
  have hψ₁ (z) : ψ z ≫ F.pullbackFst _ = θ z := IsPullback.lift_fst _ _ _ _
  have hψ₂ (z) : ψ z ≫ (F.pullback (fst C (pointBase k))).proj =
      z.fst.torusTorsor.proj ≫ C ◁ toPoint z :=
    IsPullback.lift_snd _ _ _ _
  have hact (z) : z.fst.torusTorsor.act ≫ ψ z =
      lift (fst _ _ ≫ ψ z) (snd _ _) ≫ (F.pullback (fst C (pointBase k))).act := by
    refine (F.isPullback_pullbackFst (fst C (pointBase k))).hom_ext ?_ ?_
    · rw [Category.assoc, hψ₁, (hθ z).2.2, Category.assoc, F.act_pullbackFst, comp_lift_assoc,
        lift_fst_assoc, lift_snd, Category.assoc, hψ₁]
    · rw [Category.assoc, Category.assoc, hψ₂, (F.pullback _).act_proj, lift_fst_assoc,
        Category.assoc, hψ₂, reassoc_of% z.fst.torusTorsor.act_proj]
  let m (z : BunFibreInduced P F) : z.fst.torusBundle ⟶ Bun.ofTorsor F :=
    ⟨toPoint z, ⟨ψ z, SchemeTorsor.isPullback_of_equivariant _ (hψ₂ z) (hact z), hact z⟩⟩
  refine ⟨m, fun {z w} f ↦ Bun.Hom.ext' (Over.mkIdTerminal.hom_ext _ _) ?_⟩
  -- by uniqueness of the map out of the induced torsor
  have key : f.fst.torus.map.hom ≫ θ w = θ z := by
    refine hθu z _ ⟨?_, ?_, ?_⟩
    · rw [← reassoc_of% f.fst.hom_toTorus, (hθ w).1]
      have e : f.fst.bundle.map.hom ≫ w.iso.hom.map.hom =
          z.iso.hom.map.hom ≫ f.snd.bundle.map.hom :=
        congrArg (fun φ : z.fst.bundle ⟶ w.snd.bundle ↦ φ.map.hom) f.w
      change _ ≫ w.iso.hom.map.hom ≫ _ = z.iso.hom.map.hom ≫ _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w.snd.toFixed) e).trans
        ((Category.assoc _ _ _).trans ?_))
      exact congrArg (z.iso.hom.map.hom ≫ ·) f.snd.hom_toFixed
    · rw [Category.assoc, (hθ w).2.1, reassoc_of% f.fst.torus.map.isPullback.w]
      exact congrArg (z.fst.torusTorsor.proj ≫ ·) (whiskerLeft_fst _ _)
    · rw [reassoc_of% f.fst.torus.map.act_hom, (hθ w).2.2, comp_lift_assoc, lift_fst_assoc,
        lift_snd, Category.assoc]
  refine (F.isPullback_pullbackFst (fst C (pointBase k))).hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).trans (congrArg (f.fst.torus.map.hom ≫ ·) (hψ₁ w))).trans
      (key.trans (hψ₁ z).symm)
  · refine ((Category.assoc _ _ _).trans (congrArg (f.fst.torus.map.hom ≫ ·) (hψ₂ w))).trans
      (Eq.trans ?_ (hψ₂ z).symm)
    rw [reassoc_of% f.fst.torus.map.isPullback.w, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (z.fst.torusTorsor.proj ≫ C ◁ ·) (Over.mkIdTerminal.hom_ext _ _)

include hG in
/-- **The inverse image to the fibre at `F` of a line bundle on `Bun_T` is constant**, with fibre
its value at `F`. -/
theorem pullback_class_fibre_eq_constClass
    {L : StackModule (Bun.toBase (C := C) (G := P.torusGroup))} (hL : L.IsLineBundle)
    {M : (Spec (CommRingCat.of k)).Modules} (hM : Scheme.Modules.IsLocallyFreeOfRank 1 M)
    (e : M ≅ L.obj (Bun.ofTorsor F)) :
    Units.map (StackModule.IsoClass.pullback
        (π := (BunInduced.toBunTorus : BunInduced P C ⥤ _) ⋙ Bun.toBase)
        (CategoricalPullback.π₁ _ _ : BunFibreInduced P F ⥤ BunInduced P C))
        (Units.map (StackModule.IsoClass.pullback (π := Bun.toBase)
          (BunInduced.toBunTorus : BunInduced P C ⥤ Bun C P.torusGroup)) hL.class) =
      StackModule.constClass _ hM := by
  obtain ⟨t, ht⟩ := BunFibreInduced.exists_natural_toPoint hG F
  have := hM.isVectorBundle.isQuasicoherent
  refine Units.ext (StackModule.mk_eq_mk_iff.2 ⟨?_⟩)
  have i := StackModule.pullbackIsoOfPoint L (StackModule.const _ M)
    (CategoricalPullback.π₁ _ _ ⋙ BunInduced.toBunTorus) (Bun.ofTorsor F) t ht
    (e.symm ≪≫ ((Scheme.Modules.pullbackId _).app M).symm)
  rw [StackModule.pullback_comp, StackModule.pullback_const] at i
  exact i

end HopfAlgebra.BorelTorus
