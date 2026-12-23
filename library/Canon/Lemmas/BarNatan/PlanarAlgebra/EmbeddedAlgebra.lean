/-
The planar algebra of formal complexes of embedded cobordisms up to planar isotopy.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.CompositeShows
import Canon.Lemmas.BarNatan.ArcDrawing.Exists
import Canon.Lemmas.BarNatan.ArcDrawing.Squeeze
import Canon.Lemmas.BarNatan.EmbeddedLocal.Equivalence
import Canon.Lemmas.BarNatan.PlanarAlgebra.PictureOperations
import Canon.Lemmas.BarNatan.PlanarAlgebra.PlanarIsotopies
import Canon.Lemmas.BarNatan.PlanarAlgebra.RadialOperation
import Canon.Lemmas.BarNatan.PlanarAlgebra.Relabelled
import Canon.Lemmas.BarNatan.PlanarAlgebra.RelabelledAlgebra

/-!
# The planar algebra of formal complexes up to planar isotopy

The pictures of planar arc diagrams act on the formal complexes of curves in the disc and of
surfaces in the cylinder.  If complexes count as equal that have the same summands up to planar
isotopy and up to their order, and the same matrices, then these operations form a planar algebra.

## Main results

* `RefinedNotions.exists_planarAlgebra_equalComplexes`
-/

open CategoryTheory Set BarNatan

namespace RefinedNotions

/-- **The planar algebra of formal complexes up to planar isotopy.**  A planar arc diagram acts by
any picture of it. -/
theorem exists_planarAlgebra_equalComplexes :
    ∃ A : PlanarAlgebraB fun k => Quotient (equalComplexes (range (markedPoint k))),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (P : PictureOf D (markedPoint k))
        (Ω : ∀ i, Kom (Mat_ (EmbeddedCob3l (range (markedPoint (ks i)))))),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (P.complexOp Ω) := by
  let G := fun k => EmbeddedCob3l.forget (strictMono_arg_markedPoint k) rfl
  have hG : ∀ k, (G k).IsEquivalence := fun k =>
    EmbeddedLocal.isEquivalence_forget (strictMono_arg_markedPoint k) rfl norm_markedPoint
  have := fun k => isMultiplicative_planarIsotopies (strictMono_arg_markedPoint k) rfl
  have hpic : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k),
      Nonempty (PictureOf D (markedPoint k)) := fun D =>
    nonempty_pictureOf D norm_markedPoint (strictMono_arg_markedPoint _)
  let IsOp : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}, PlanarArcDiagram (Fin d) ks k →
      ((∀ i, EmbeddedCob3l (range (markedPoint (ks i)))) ⥤ EmbeddedCob3l (range (markedPoint k))) →
      Prop := fun {_ _ k} D F => ∃ P : PictureOf D (markedPoint k), F = P.op
  have key := exists_planarAlgebra_of_isRelabelled
    (W := fun k => planarIsotopies (range (markedPoint k)))
    (fun k => planarIsotopies_inv (strictMono_arg_markedPoint k) rfl)
    (fun k X h => Cob3l.not_isZero _ ((G k).map_isZero h)) IsOp
    (fun D => (hpic D).elim fun P => ⟨_, P, rfl⟩)
    (by
      rintro d ks k D F ⟨P, rfl⟩
      exact P.isSlotAdditive_op)
    (by
      rintro d ks k D F ⟨P, rfl⟩ X Y f hf
      exact planarIsotopies_op_map P.toArcPicture hf)
    (by
      rintro d ks k D F F' ⟨P, rfl⟩ ⟨P', rfl⟩
      obtain ⟨D, rfl⟩ := D.exists_mk
      exact ArcPicture.exists_natIso_op P.shows P'.shows)
    (fun k D h => by
      obtain ⟨D, rfl⟩ := D.exists_mk
      exact ⟨_, ⟨⟨radialPicture k, shows_radialPicture D h⟩, rfl⟩, exists_natIso_radialPicture k⟩)
    (by
      rintro d ks k _ e ls D' _ ⟨c, c', c'', rfl, h, rfl, hc⟩
      obtain rfl : (fun i => .mk (c' i)) = D' := funext h
      obtain ⟨P⟩ := hpic (.mk c)
      choose Q hQ using fun i => exists_pictureOf_hole_lt (hpic (.mk (c' i))).some
      exact ⟨P.op, fun i => (Q i).op, _, ⟨P, rfl⟩, fun i => ⟨Q i, rfl⟩,
        ⟨⟨P.comp (fun i => (Q i).toArcPicture) hQ, ArcPicture.Shows.comp hQ P.shows
          (fun i => (Q i).shows) hc⟩, rfl⟩, P.exists_natIso_comp (fun i => (Q i).toArcPicture) hQ⟩)
  have hr : ∀ r : ∀ k, Kom (Mat_ (EmbeddedCob3l (range (markedPoint k)))) →
      Kom (Mat_ (EmbeddedCob3l (range (markedPoint k)))) → Prop,
      (fun k => IsRelabelled (planarIsotopies (range (markedPoint k)))) = r →
      ∃ A : PlanarAlgebraB fun k => Quot (r k),
        ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) F, IsOp D F →
          ∀ Ω, A.op D (fun i => Quot.mk _ (Ω i)) = Quot.mk _ (complexOperation F Ω) := by
    rintro _ rfl
    exact key
  obtain ⟨A, hA⟩ := hr _ (funext fun k =>
    (equivalence_isRelabelled (strictMono_arg_markedPoint k) rfl).eqvGen_eq.symm)
  exact ⟨A, fun D P Ω => hA D _ ⟨P, rfl⟩ Ω⟩

end RefinedNotions
