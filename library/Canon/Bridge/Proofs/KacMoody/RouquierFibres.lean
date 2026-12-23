/-
The shifted 1-morphisms of `KacMoody.A` over the weights of a covering lattice.
-/
import Canon.Bridge.Proofs.KacMoody.RouquierEquiv
import Canon.Bridge.Proofs.KacMoody.ColourExhaustion
import Canon.Bridge.Proofs.KTheory.Fibres
import Canon.Bridge.Proofs.QuantumGroup.Datum

/-!
# Shifted 1-morphisms of Rouquier's algebra over a covering lattice

When a root datum on a lattice `Y` maps by `π` to simple roots and coroots in `X`, the shifted
words of `KacMoody.A` from `π y` to `mu` split by the weight in `Y` at which they end. Each
part is the category of shifted paths of the graded slice presentation from `y` to that weight,
and there are no morphisms between different parts.

## Main definitions

* `KacMoody.RouquierBridge.pathFunctor`: the inclusion of one part.
* `KacMoody.RouquierBridge.fibreDecomposition`: the decomposition.
-/

universe u v v' w

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody.RouquierBridge

open Canon (KLRParameters RootDatum SignedIndex TwoPresentation GradedTwoQuiver gradedTwoKacMoody)
open QuantumGroup (CartanDatum)

variable {I : Type u} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] {k : Type w} [CommRing k] {C : CartanDatum I}
  {R : RootDatum C.toOther Y} {P : KLRParameters C.toOther k} {α : I → X} {h : I → X →+ ℤ}
  {π : Y →+ X} (hroot : ∀ i, π (R.root i) = α i) (hco : ∀ i y, h i (π y) = R.coroot i y)
  (H : IsGradedDatum C α h k P.Q)

include hco in
omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
/-- The degrees of corresponding generators agree. -/
theorem degree_toGenerator (y : Y) (G : Gen I X (InvGen h))
    (hG : Gen.reg (invReg h) G = π y) :
    Canon.TwoKacMoody.Generator.degree R y (toGenerator h G) =
      Gen.deg C h (invDeg C h) G := by
  rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩
  all_goals
    simp only [Gen.reg, invReg] at hG
    simp [toGenerator, Canon.TwoKacMoody.Generator.degree, Gen.deg, invDeg, Canon.CartanDatum.dot,
      ← hco, ← hG, C.cartan_diag, mul_comm]
  ring

variable (y : Y) (mu : X)

/-- The weights over `mu`. -/
abbrev Fibre : Type v' := {ν : Y // π ν = mu}

/-- The shifted paths from `y` to a weight over `mu`, as shifted words from `π y` to `mu`. -/
def pathFunctor (ν : Fibre (π := π) mu) :
    (gradedTwoKacMoody R P).ShiftedPath y ν ⥤ ShiftedHom H (π y) mu where
  obj M := Shifted.Hom.mk ⟨M.path.map toLetter,
    (wordAct_map_toLetter (deg := Canon.TwoKacMoody.Generator.degree R) hroot M.path y).trans
      ((congrArg π M.weight_eq).trans ν.2)⟩ M.shift
  map {M N} f :=
    ⟨(homEquiv hroot hco P.Q_self P.Q_swap (degree_toGenerator hco) y M.path N.path
      (M.shift - N.shift) f).1, (homEquiv hroot hco P.Q_self P.Q_swap (degree_toGenerator hco) y
      M.path N.path (M.shift - N.shift) f).2⟩
  map_id _ := Subtype.ext (Hom₂.mk_congr (map_one _))
  map_comp f g := Subtype.ext (homEquiv_vertical hroot hco P.Q_self P.Q_swap
    (degree_toGenerator hco) _ _ _ _ _ f g)

instance (ν : Fibre (π := π) mu) : (pathFunctor hroot hco H y mu ν).Additive where
  map_add {M N f g} := Subtype.ext (congrArg Subtype.val
    (map_add (homEquiv hroot hco P.Q_self P.Q_swap (degree_toGenerator hco) y M.path N.path
      (M.shift - N.shift)) f g))

instance (ν : Fibre (π := π) mu) : (pathFunctor hroot hco H y mu ν).Faithful where
  map_injective {M N} _ _ e := (homEquiv hroot hco P.Q_self P.Q_swap (degree_toGenerator hco) y
    M.path N.path (M.shift - N.shift)).injective (Subtype.ext (congrArg Subtype.val e))

instance (ν : Fibre (π := π) mu) : (pathFunctor hroot hco H y mu ν).Full where
  map_surjective {M N} φ :=
    ⟨(homEquiv hroot hco P.Q_self P.Q_swap (degree_toGenerator hco) y
      M.path N.path (M.shift - N.shift)).symm ⟨φ.1, φ.2⟩, Subtype.ext (congrArg Subtype.val
      ((homEquiv hroot hco P.Q_self P.Q_swap (degree_toGenerator hco) y
        M.path N.path (M.shift - N.shift)).apply_symm_apply ⟨φ.1, φ.2⟩))⟩

/-- The decomposition of the shifted words from `π y` to `mu` by their weights in `Y`. -/
def fibreDecomposition :
    KTheory.FibreDecomposition (pathFunctor hroot hco H y mu) where
  fib M := ⟨y + (gradedTwoKacMoody R P).quiver.pathWeight (M.1.1.map toSigned),
    (wordAct_eq (deg := Canon.TwoKacMoody.Generator.degree R) hroot M.1.1 y).symm.trans M.1.2⟩
  sec M ν e := ⟨M.1.1.map toSigned, congrArg Subtype.val e, M.2⟩
  secIso M ν e := eqToIso (Shifted.Hom.ext (Subtype.ext (map_toLetter_map_toSigned _)) rfl)
  fib_obj ν M := Subtype.ext <| by
    refine Eq.trans ?_ M.weight_eq
    exact congrArg (fun w => y + (gradedTwoKacMoody R P).quiver.pathWeight w)
      (map_toSigned_map_toLetter M.path)
  orthogonal M N f hMN := Subtype.ext <| by
    obtain ⟨m, hm, e⟩ := Hom₂.exists_mk f.1
    have h0 := toOther_mem_diagrams (k := k) (R := R.toGeneralized)
      (deg := Canon.TwoKacMoody.Generator.degree R) hm
    rw [GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single] at h0
    have hempty : {p : FreeMonoid _ | GradedTwoQuiver.IsDiagram
        (Q := Canon.TwoKacMoody.quiver R.toGeneralized (Canon.TwoKacMoody.Generator.degree R))
        (M.1.1.map toSigned) p.toList (N.1.1.map toSigned)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun p hp =>
        hMN (Subtype.ext (congrArg (y + ·) (GradedTwoQuiver.IsDiagram.pathWeight_eq hp)))
    rw [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h0
    have hm0 : m = 0 := by
      have := ofOther_toOther (k := k) (R := R.toGeneralized)
        (deg := Canon.TwoKacMoody.Generator.degree R) hm
      rw [← this, h0, map_zero]
    subst hm0
    exact e.trans Hom₂.mk_zero

end KacMoody.RouquierBridge
