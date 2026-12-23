/-
Pieces with colours equal to the colour of the union.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamPieces

/-!
# Unions of pieces of one colour

Pieces whose colours equal that of a sheet, with networks of the prescription, maps onto the sheet
and common circles, are the networks of pieces of the sheet at its seams.

## Main results

* `FieldTheoryResults.RTDefect.exists_seamPieces`: the pieces, compared with the given ones.
-/

open Set Function CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Pieces of one colour are seam pieces**, with the same maps, circles and figures. -/
theorem exists_seamPieces {ι Λ : Type} [Finite ι] [Finite Λ] {B : WallAlgebra θ}
    {Y : WorldSheet k B.obj} (hY : IsWallSheet Y) (alg : ι → WallAlgebra θ)
    (halg : ∀ p, alg p = B) (sheet : ∀ p, WorldSheet k (alg p).obj)
    (hwall : ∀ p, IsWallSheet (sheet p)) (D : ∀ p, Double (sheet p))
    (net : ∀ p, Network (sheet p)) (hnet : ∀ p, (net p).IsFRS (D p))
    (map : ∀ p, (sheet p).carrier → Y.carrier) (own : Λ → Bool → ι)
    (hown : ∀ l, own l false ≠ own l true) (rim : ∀ l s, Circle → (sheet (own l s)).carrier)
    (hrim : ∀ l s, Continuous (rim l s) ∧ range (rim l s) =
      connectedComponentIn ((𝓡∂ 2).boundary (sheet (own l s)).carrier) (rim l s 1))
    (hrinj : Injective fun p : (Λ × Bool) × Circle =>
      (⟨own p.1.1 p.1.2, rim p.1.1 p.1.2 p.2⟩ : Σ p, (sheet p).carrier))
    (hkept : ∀ p, IsClosed {x : (sheet p).carrier | x ∈ (𝓡∂ 2).boundary (sheet p).carrier ∧
      ∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨p, x⟩})
    (hsmooth : ∀ p x, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (map p) x ∧
      Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (map p) x))
    (hor : ∀ p, ∀ x ∈ (𝓡∂ 2).interior (sheet p).carrier,
      (sheet p).orientation.PreservesAt Y.orientation (map p) x)
    (hloc : ∀ p x, (∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨p, x⟩) →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (map p) x)
    (hseam : ∀ l z, map _ (rim l false z) = map _ (rim l true z) ∧
      ∀ s, map _ (rim l s z) ∈ (𝓡∂ 2).interior Y.carrier)
    (hcases : ∀ p q : Σ p, (sheet p).carrier, map p.1 p.2 = map q.1 q.2 → p = q ∨
      ∃ l s z, p = ⟨own l s, rim l s z⟩ ∧ q = ⟨own l (!s), rim l (!s) z⟩)
    (hcover : ∀ y, ∃ p x, map p x = y)
    (port : ∀ l s, (sheet (own l s)).Bdry)
    (hport : ∀ l s, (sheet (own l s)).bdryPt (port l s) = rim l s 1)
    (hports : ∀ p b, (sheet p).bdryPt b ∈
        {x : (sheet p).carrier | x ∈ (𝓡∂ 2).boundary (sheet p).carrier ∧
          ∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨p, x⟩} ∨
      ∃ l s, (⟨own l s, port l s⟩ : Σ p, (sheet p).Bdry) = ⟨p, b⟩)
    (hins : ∀ p b, (∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠
        ⟨p, (sheet p).bdryPt b⟩) → ∃ b', Y.bdryPt b' = map p ((sheet p).bdryPt b))
    (hins' : ∀ b', ∃ p b, (∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠
        ⟨p, (sheet p).bdryPt b⟩) ∧ Y.bdryPt b' = map p ((sheet p).bdryPt b)) :
    ∃ (S : SeamPieces Y) (e : ι ≃ S.Index) (c : Λ ≃ S.Seam)
      (u : ∀ p, (S.sheet (e p)).carrier ≃ₜ (sheet p).carrier),
      (∀ p x, S.union.map (e p) x = map p (u p x)) ∧
      (∀ l s z, (⟨S.union.own (c l) s, S.union.rim (c l) s z⟩ : Σ i, (S.sheet i).carrier) =
        ⟨e (own l s), (u _).symm (rim l s z)⟩) ∧
      ∀ p {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
        (Ψ : (sheet p).carrier × ℝ → V.carrier),
        placedFigure (fun q => Ψ (u p q.1, q.2)) (S.double (e p)).height (S.net (e p)) =
          placedFigure Ψ (D p).height (net p) := by
  obtain rfl : alg = fun _ => B := funext halg
  choose d π hc hsh hfaces using fun p => (hnet p).2.2
  choose insertion hinsertion using hins
  let S : SeamPieces Y := {
    Index := ι
    Seam := Λ
    sheet := sheet
    wall := hwall
    wall' := hY
    union := {
      depth := d
      proj := π
      isCollar := hc
      map := map
      continuous_map := fun p => continuous_iff_continuousAt.2 fun x => (hsmooth p x).1.continuousAt
      own := own
      rim := rim
      continuous_rim := fun l s => (hrim l s).1
      injective_rim := hrinj
      range_rim := fun l s => (hrim l s).2
      kept := _
      isClosed_kept := hkept
      mem_kept_iff := fun _ _ => Iff.rfl
      isLocalDiffeomorphAt := hloc
      seam := fun l z => (hseam l z).1
      seam_interior := fun l s z => (hseam l z).2 s
      eq_cases := hcases
      cover := hcover }
    own_ne := hown
    double := D
    net := net
    isFRS := hnet
    shifted := hsh
    faces := hfaces
    port := port
    bdryPt_port := hport
    port_cases := hports
    insertion := fun p b h => insertion p b h.2
    bdryPt_insertion := fun p b h => hinsertion p b h.2
    exists_insertion := fun b' => by
      obtain ⟨p, b, hb, e⟩ := hins' b'
      exact ⟨p, b, ⟨(sheet p).bdryPt_boundary b, hb⟩,
        Y.bdryPt_injective ((hinsertion p b hb).trans e.symm)⟩
    smooth := fun p x => (hsmooth p x).1
    immersion := fun p x => (hsmooth p x).2
    preserves := hor }
  exact ⟨S, Equiv.refl _, Equiv.refl _, fun p => Homeomorph.refl _,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

end FieldTheoryResults.RTDefect

end
