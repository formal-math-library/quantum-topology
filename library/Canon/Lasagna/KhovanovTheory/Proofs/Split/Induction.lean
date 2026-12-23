/-
Induction on the cobordisms between drawn records.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.PresentingMovies
import Canon.Lasagna.KhovanovTheory.Proofs.DrawnRecord

/-!
# Induction on cobordisms between drawn records

Every cobordism between drawn records is, up to isotopy, a stack of cobordisms that show single
steps between drawn records.

## Main results

* `Lasagna.DrawnRecord.cobordism_induction`.
-/

noncomputable section

open BarNatan
open scoped Manifold

namespace Lasagna.DrawnRecord

/-- **A property of cobordisms between drawn records** that holds for products and for shown
steps and passes to stacks and along isotopies holds for all cobordisms. -/
theorem cobordism_induction {P : ∀ X Y : DrawnRecord, Knot.LinkCobordism X.link Y.link → Prop}
    (hcyl : ∀ X : DrawnRecord, P X X (Knot.LinkCobordism.cylinder X.link))
    (hstep : ∀ {X Y : DrawnRecord} (σ : MovieStep X.diagram Y.diagram)
      (E : Knot.LinkCobordism X.link Y.link), σ.toKnot.IsShownBy X.frame Y.frame E → P X Y E)
    (hstack : ∀ {X Y Z : DrawnRecord} (S : Knot.LinkCobordism X.link Y.link)
      (T : Knot.LinkCobordism Y.link Z.link), P X Y S → P Y Z T → P X Z (S.stack T))
    (hiso : ∀ {X Y : DrawnRecord} {S S' : Knot.LinkCobordism X.link Y.link},
      S.IsotopicB S' → P X Y S → P X Y S')
    (X Y : DrawnRecord) (S : Knot.LinkCobordism X.link Y.link) : P X Y S := by
  obtain ⟨m, J, hm, hJ⟩ := BarNatan.exists_movie_represents X.frame Y.frame
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 X.shows')
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 Y.shows') S
  suffices key : ∀ {B : OrientedTangleDiagram []} (m : Movie X.diagram B)
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) (G : Knot.Frame B.toCode)
      (hG : B.IsPlaneRecord G) (S : Knot.LinkCobordism X.link G.link),
      m.toKnot.Represents X.frame J G S → m.HasPlaneFrames J → P X ⟨B, G, hG⟩ S from
    key m J Y.frame Y.shows' S hm hJ
  clear hm hJ S J m
  intro B m
  induction m with
  | nil =>
    intro J G hG S hm _
    obtain ⟨-, rfl, he⟩ := (Knot.Movie.represents_nil _ _ _ _).1 hm
    exact hiso he.symm (hcyl X)
  | @cons W V m s ih =>
    intro J G hG S hm hJ
    rcases m with _ | ⟨m', s'⟩
    · obtain ⟨-, hs⟩ := (Knot.Movie.represents_single s.toKnot X.frame J G S).1 hm
      exact hstep (X := X) (Y := ⟨V, G, hG⟩) s S hs
    · obtain ⟨J', K, S₁, E, rfl, h₁, h₂, he⟩ :=
        (Knot.Movie.represents_snoc_snoc (Movie.toKnot m') s'.toKnot s.toKnot X.frame J G S).1 hm
      obtain ⟨J₀, K', e, hK, hp⟩ := (Movie.hasPlaneFrames_snoc_snoc m' s' s).1 hJ
      obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      obtain rfl : K = K' := eq_of_heq (Sigma.mk.inj_iff.1 (List.singleton_inj.1 e')).2
      exact hiso he.symm (hstack (Y := ⟨W, K, hK⟩) (Z := ⟨V, G, hG⟩) S₁ E (ih J' K hK S₁ h₁ hp)
        (hstep (X := ⟨W, K, hK⟩) (Y := ⟨V, G, hG⟩) s E h₂))

end Lasagna.DrawnRecord

end
