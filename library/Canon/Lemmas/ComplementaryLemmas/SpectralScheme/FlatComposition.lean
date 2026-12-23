import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.ExtensionOfScalars
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Flat

/-!
# Flat maps and equivalences of ring spectra

A map of ring spectra induces a homomorphism of graded rings on homotopy groups. Composites of flat
maps are flat. A map that is bijective on all homotopy groups is flat, and a flat map that is
bijective on `π₀` is bijective on all homotopy groups.

## Main results

* `ComplementaryLemmas.SpectralScheme.isFlatMap_iff`
* `ComplementaryLemmas.SpectralScheme.isFlatMap_comp`
* `ComplementaryLemmas.SpectralScheme.isFlatMap_of_bijective`
* `ComplementaryLemmas.SpectralScheme.bijective_homotopyPieceMap`
-/

open CategoryTheory DirectSum FurtherNotions FurtherTheory TensorProduct

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

open HomotopyPiece StableConjugation

variable {A B C : CommutativeRingSpectrum} (φ : A ⟶ B) (ψ : B ⟶ C) {k l : ℤ}

theorem homotopyPieceMap_comp (x : HomotopyPiece A.obj k) :
    homotopyPieceMap (φ ≫ ψ) k x = homotopyPieceMap ψ k (homotopyPieceMap φ k x) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  rw [homotopyPieceMap_ofLoop, homotopyPieceMap_ofLoop, homotopyPieceMap_ofLoop]
  rfl

theorem homotopyPieceMap_pairing (x : HomotopyPiece A.obj k) (y : HomotopyPiece A.obj l) :
    homotopyPieceMap φ (k + l) (pairing A.obj k l x y) =
      pairing B.obj k l (homotopyPieceMap φ k x) (homotopyPieceMap φ l y) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_ofLoop y
  rw [pairing_ofLoop, homotopyPieceMap_ofLoop, homotopyPieceMap_ofLoop, pairing_ofLoop,
    Units.smul_def, map_zsmul, homotopyPieceMap_ofLoop]
  exact congrArg _ (congrArg _ (GenLoop.ext _ _ fun t => φ.hom.f_μ _ _ _ rfl _ _))

/-- A map of ring spectra is linear on homotopy groups. -/
theorem homotopyPieceMap_smul (a : HomotopyPiece A.obj 0) (x : HomotopyPiece A.obj k) :
    homotopyPieceMap φ k (a • x) = homotopyPieceMap φ 0 a • homotopyPieceMap φ k x := by
  have h {i j : ℤ} (hij : i = j) (z : HomotopyPiece A.obj i) :
      homotopyPieceMap φ j (@Eq.rec ℤ i (fun a _ => HomotopyPiece A.obj a) z j hij) =
        @Eq.rec ℤ i (fun a _ => HomotopyPiece B.obj a) (homotopyPieceMap φ i z) j hij := by
    subst hij
    rfl
  refine (h (zero_add k) _).trans ?_
  exact congrArg (fun z => @Eq.rec ℤ (0 + k) (fun a _ => HomotopyPiece B.obj a) z k (zero_add k))
    (homotopyPieceMap_pairing φ a x)

/-- The homomorphism of rings `π₀A → π₀B`. -/
def pi0Map : HomotopyPiece A.obj 0 →+* HomotopyPiece B.obj 0 where
  __ := homotopyPieceMap φ 0
  map_one' := by
    refine (homotopyPieceMap_ofLoop φ _ _ _).trans (congrArg (ofLoop _ _) ?_)
    refine (mapLoop_stabilize φ.hom.toHom _).trans (congrArg (stabilize _)
      ((mapLoop_stabilize φ.hom.toHom _).trans (congrArg (stabilize _) ?_)))
    exact GenLoop.ext _ _ fun _ => φ.hom.f_ι
  map_mul' := homotopyPieceMap_smul φ

/-- Flat maps in terms of the induced maps on homotopy groups. -/
theorem isFlatMap_iff : IsFlatMap φ ↔ (pi0Map φ).Flat ∧
    ∀ k, ExtendsScalars (pi0Map φ) (homotopyPieceMap φ k) := by
  refine ⟨fun ⟨f, hf, h⟩ => ?_, fun h => ⟨pi0Map φ, fun _ => rfl, h⟩⟩
  obtain rfl : f = pi0Map φ := RingHom.ext hf
  exact h

theorem pi0Map_comp : pi0Map (φ ≫ ψ) = (pi0Map ψ).comp (pi0Map φ) :=
  RingHom.ext (homotopyPieceMap_comp φ ψ)

/-- Composites of flat maps are flat. -/
theorem isFlatMap_comp {φ : A ⟶ B} {ψ : B ⟶ C} (hφ : IsFlatMap φ) (hψ : IsFlatMap ψ) :
    IsFlatMap (φ ≫ ψ) := by
  rw [isFlatMap_iff] at hφ hψ ⊢
  rw [pi0Map_comp]
  refine ⟨hφ.1.comp hψ.1, fun k => ?_⟩
  have h : homotopyPieceMap (φ ≫ ψ) k = (homotopyPieceMap ψ k).comp (homotopyPieceMap φ k) :=
    AddMonoidHom.ext (homotopyPieceMap_comp φ ψ)
  rw [h]
  exact (extendsScalars_comp_iff (hφ.2 k) (homotopyPieceMap_smul ψ)).2 (hψ.2 k)

/-- A map that is bijective on all homotopy groups is flat. -/
theorem isFlatMap_of_bijective {φ : A ⟶ B}
    (h : ∀ k, Function.Bijective (homotopyPieceMap φ k)) : IsFlatMap φ :=
  (isFlatMap_iff φ).2 ⟨.of_bijective (h 0), fun k =>
    (extendsScalars_iff_bijective (h 0) (homotopyPieceMap_smul φ)).2 (h k)⟩

/-- A flat map that is bijective on `π₀` is bijective on all homotopy groups. -/
theorem bijective_homotopyPieceMap {φ : A ⟶ B} (hφ : IsFlatMap φ)
    (h : Function.Bijective (homotopyPieceMap φ 0)) (k : ℤ) :
    Function.Bijective (homotopyPieceMap φ k) :=
  (extendsScalars_iff_bijective (f := pi0Map φ) h (homotopyPieceMap_smul φ)).1
    (((isFlatMap_iff φ).1 hφ).2 k)

end ComplementaryLemmas.SpectralScheme
