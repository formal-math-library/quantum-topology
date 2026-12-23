import Canon.ClassicalLanglands.WeilPairing.Proofs
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Unit
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelInduction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunDualClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunInducedClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTrivialClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FibreClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RootClass
import Canon.Lemmas.Comodule.TrivialInvariant

/-!
# The square root of the determinant, for families with their induced torsors

The claims are identities between classes of line bundles on the stacks, computed from the
multiplicativity, the duality and the twist formula of the determinant of cohomology.

## Main results

* `ClassicalLanglands.squareRoot_determinant_bunInduced`: the claims for families of torsors of the
  Borel subgroup that carry their induced torsors.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DetCohomology HopfAlgebra  TensorProduct

namespace ClassicalLanglands

open StackModule in
/-- The claims for families of `B`-torsors that carry their induced torsors: `det_G` and `R` are
line bundles, `det_G` on `Bun_B` comes from `Bun_T`, where it is `R ⊗ R`, and on the fibre at `F` it
is the square of the constant line `R_F`. -/
theorem squareRoot_determinant_bunInduced {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hG : HopfAlgebra.IsReductive k H) (P : BorelTorus k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (θ : C.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    (Bun.detAdjoint H C).IsLineBundle ∧ (P.radicalDet C θ).IsLineBundle ∧
      Nonempty ((Bun.detAdjoint H C).pullback
          (BorelTorus.BunInduced.toBunGroupOverTorus (P := P)) ≅
        (P.detRestriction C).pullback BorelTorus.BunInduced.toBunTorus) ∧
      Nonempty (P.detRestriction C ≅ (P.radicalDet C θ).tensor (P.radicalDet C θ)) ∧
      ∀ F : SchemeTorsor
          ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C,
        Nonempty ((Bun.detAdjoint H C).pullback (BorelTorus.BunFibreInduced.toBunGroup P F) ≅
          (StackModule.const _ ((P.radicalDet C θ).obj (Bun.ofTorsor F))).tensor
            (StackModule.const _ ((P.radicalDet C θ).obj (Bun.ofTorsor F)))) := by
  obtain ⟨-, -, ⟨μ, hμ⟩, ⟨ν, hν⟩, ⟨τ, hτ⟩⟩ := detCohomology_weilPairing_proved C.hom
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    isVectorBundle_structureModule _
  let g := HopfAlgebra.adjointComodule k H
  let gT := g.restrict P.torus.toCoalgHom
  let n := P.radicalComodule
  have lG : (Bun.detAdjoint H C).IsLineBundle := Bun.isLineBundle_normalisedDet g hO
  have lT : (P.detRestriction C).IsLineBundle := Bun.isLineBundle_normalisedDet gT hO
  have lR : (P.radicalDet C θ).IsLineBundle :=
    Bun.isLineBundle_normalisedDet n hθ.isVectorBundle
  let rc {L : C.left.Modules} (hL : L.IsVectorBundle) (V : FDComod k (AddMonoidAlgebra k X)) :=
    Bun.repClass C hL V
  -- the constants
  have hc : ∀ {L : C.left.Modules} (hL : L.IsVectorBundle)
      (V : FDComod k (AddMonoidAlgebra k X)),
      constClass (Bun.toBase (C := C) (G := P.torusGroup))
          (Bun.isLocallyFreeOfRank_trivialDet V hL) =
        rc hL (FDComod.trivialRep (k := k) (AddMonoidAlgebra k X) k) ^ Module.finrank k V := by
    intro L hL V
    let W := FDComod.trivialRep (k := k) (AddMonoidAlgebra k X) (Fin (Module.finrank k V) → k)
    have hW : ∀ x : W, W.coact x = x ⊗ₜ[k] 1 := fun x => rfl
    have hd : Module.finrank k W = Module.finrank k V := Module.finrank_fin_fun k
    refine (Bun.repClass_trivial hL V W hW hd).symm.trans ?_
    exact (FDComod.eq_pow_finrank_of_trivial (rc hL) (Bun.repClass_eq_mul hL hμ) W hW).trans
      (congrArg (_ ^ ·) hd)
  -- (3)
  have h3 : lT.class = lR.class * lR.class := by
    refine (Bun.class_normalisedDet gT hO).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· * ·) (Bun.class_normalisedDet n hθ.isVectorBundle).symm
      (Bun.class_normalisedDet n hθ.isVectorBundle).symm)
    rw [hc hO gT, hc hθ.isVectorBundle n, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact P.adjoint_div_eq_sq hG (rc hO) (rc hθ.isVectorBundle) _ _
      (Bun.repClass_eq_mul hO hμ) (Bun.repClass_eq_mul hθ.isVectorBundle hμ)
      (fun V W ⟨e⟩ => Bun.repClass_congr hO e)
      (FDComod.eq_pow_finrank_of_trivial _ (Bun.repClass_eq_mul hO hμ))
      (Bun.repClass_dual hθ hθω hν) (Bun.repClass_twist rfl hO hθ hτ)
  -- (2)
  let p := (BorelTorus.BunInduced.toBunTorus :
    BorelTorus.BunInduced P C ⥤ Bun C P.torusGroup)
  let pG := (BorelTorus.BunInduced.toBunGroupOverTorus :
    BorelTorus.BunInduced P C ⥤ Bun C P.ambientGroup)
  have hGT : ∀ V : FDComod k H, BorelTorus.groupHom P C (Bun.repClass C hO V) =
      BorelTorus.torusHom P C (Bun.repClass C hO (V.restrict P.torus.toCoalgHom)) :=
    P.eq_map_restrict (BorelTorus.torusHom P C)
      (fun V => BorelTorus.groupHom P C (Bun.repClass C hO V))
      (fun W => BorelTorus.borelHom P C (Bun.repClass C hO W)) (Bun.repClass C hO)
      (fun S hS => (congrArg _ (Bun.repClass_eq_mul hO hμ S hS)).trans (map_mul _ _ _))
      (Bun.repClass_eq_mul hO hμ) (BorelTorus.groupClass_eq_borelClass P C hO)
      (fun W hW => BorelTorus.borelClass_eq_torusHom P C hO (P.injective_torusRadical hG) W hW)
  have hconst : ∀ {M : (Spec (CommRingCat.of k)).Modules}
      (hM : Scheme.Modules.IsLocallyFreeOfRank 1 M),
      BorelTorus.groupHom P C (constClass _ hM) = BorelTorus.torusHom P C (constClass _ hM) := by
    intro M hM
    have : M.IsQuasicoherent := hM.isVectorBundle.isQuasicoherent
    refine Units.ext (mk_eq_mk_iff.2 ⟨?_⟩)
    exact StackModule.pullbackConstIso (π := Bun.toBase (C := C) (G := P.ambientGroup))
        (M := M) (F := pG) ≪≫
      (StackModule.pullbackConstIso (π := Bun.toBase (C := C) (G := P.torusGroup))
        (M := M) (F := p)).symm
  have h2 : BorelTorus.groupHom P C lG.class = BorelTorus.torusHom P C lT.class := by
    refine (congrArg (BorelTorus.groupHom P C) (Bun.class_normalisedDet g hO)).trans ?_
    refine Eq.trans ?_
      (congrArg (BorelTorus.torusHom P C) (Bun.class_normalisedDet gT hO)).symm
    refine (map_mul _ _ _).trans (Eq.trans ?_ (map_mul _ _ _).symm)
    refine congrArg₂ (· * ·) (hGT g) ?_
    refine (map_inv _ _).trans (Eq.trans ?_ (map_inv _ _).symm)
    exact congrArg _ ((hconst _).trans
      (congrArg (BorelTorus.torusHom P C) rfl))
  have e2 : Nonempty ((Bun.detAdjoint H C).pullback pG ≅ (P.detRestriction C).pullback p) :=
    mk_eq_mk_iff.1 (Units.ext_iff.1 h2)
  refine ⟨lG, lR, e2, (IsLineBundle.class_eq_iff lT (lR.tensor lR)).1
    (h3.trans (IsLineBundle.class_eq_mul _ _ _ (Iso.refl _)).symm), fun F => ?_⟩
  · let M := (P.radicalDet C θ).obj (Bun.ofTorsor F)
    have hM : Scheme.Modules.IsLocallyFreeOfRank 1 M := lR.isLocallyFree _
    let π₁ : BorelTorus.BunFibreInduced P F ⥤ BorelTorus.BunInduced P C :=
      Limits.CategoricalPullback.π₁ _ _
    let ψ := IsoClass.pullback (π := p ⋙ Bun.toBase) π₁
    have hF : Units.map ψ (BorelTorus.torusHom P C lR.class) = constClass _ hM :=
      BorelTorus.pullback_class_fibre_eq_constClass hG F lR hM (Iso.refl _)
    have h4 : Units.map ψ (BorelTorus.groupHom P C lG.class) =
        ((isLineBundle_const (π₁ ⋙ p ⋙ Bun.toBase) hM).tensor
          (isLineBundle_const _ hM)).class := by
      refine (congrArg (Units.map ψ) (h2.trans ((congrArg _ h3).trans (map_mul _ _ _)))).trans ?_
      refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) hF hF).trans ?_)
      exact (IsLineBundle.class_eq_mul _ _ _ (Iso.refl _)).symm
    exact (StackModule.nonempty_pullback_iso_congr _
      (BorelTorus.BunFibreInduced.toBunGroupOverTorus_eq P F).symm
      (fun ρ => (StackModule.const ρ M).tensor (StackModule.const ρ M))).2
      (nonempty_pullback_of_class_eq lG π₁ pG
        ((isLineBundle_const (π₁ ⋙ p ⋙ Bun.toBase) hM).tensor (isLineBundle_const _ hM)) h4)

end ClassicalLanglands
