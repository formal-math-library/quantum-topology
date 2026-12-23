import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismLow.Structured.Proofs.Opens.Deform

/-!
# Deformations of values inside classes of bordisms with fields

A family of maps of values over the unit interval whose homotopy carries one subdiagram of
bordisms with fields into another gives homotopic maps between the two.  If it starts at the
identity, keeps two nested subdiagrams and ends in the smaller, their inclusion is a weak
equivalence at every index.

## Main results

* `CobordismSingularities.Collar.homotopyClass_restrictMap_eq`: homotopic maps of subdiagrams.
* `CobordismSingularities.Collar.isWeakEquivalence_homOfLE_of_deformation`: the inclusion.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Opens
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

variable {n : ℕ} {D E : FieldType n} (v : C(I × D.Value, E.Value))
  (hv : ∀ t W x, D.IsAdmissible W x → E.IsAdmissible W (atTime v t x))

/-- The homotopy of a family of maps of values carries `S` into `T`: every member of `S`, moved at
any times, is in `T`. -/
def DeformsInto (S : Local.Sub (fieldBord D)) (T : Local.Sub (fieldBord E)) : Prop :=
  ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : ((fieldBord D).obj d).obj L)
    (u : C(TopologicalSimplex L.unop.len, I)), S.Mem z →
      T.Mem (d := d) (l := L) (deformValue v hv u z)

variable {v hv}

/-- A deformation maps a subdiagram into another at each time. -/
theorem DeformsInto.mapsInto {S : Local.Sub (fieldBord D)} {T : Local.Sub (fieldBord E)}
    (h : DeformsInto v hv S T) (t : I) :
    Local.Sub.MapsInto (fieldBordMap (atTime v t) (hv t)) S T := fun {d L} z hz ↦ by
  have e : deformValue v hv (ContinuousMap.const (TopologicalSimplex L.unop.len) t) z =
      ((fieldBordMap (atTime v t) (hv t)).app d).app L z :=
    deformValue_eq_mapValue v hv _ (fun _ ↦ rfl) z
  exact e ▸ h z (ContinuousMap.const _ t) hz

/-- The maps at the two ends of a deformation are homotopic as maps of the subdiagrams. -/
theorem homotopyClass_restrictMap_eq {S : Local.Sub (fieldBord D)} {T : Local.Sub (fieldBord E)}
    (h : DeformsInto v hv S T) (d : Local.Index n) :
    HomotopyClass.mk ((Local.Sub.restrictMap (fieldBordMap (atTime v 0) (hv 0)) S T
        (h.mapsInto 0)).app d) =
      HomotopyClass.mk ((Local.Sub.restrictMap (fieldBordMap (atTime v 1) (hv 1)) S T
        (h.mapsInto 1)).app d) := by
  let H : S.toDiagram.obj d ⊗ Δ[1] ⟶ T.toDiagram.obj d :=
    { app := fun L ↦ ↾fun z ↦ ⟨deformValue v hv (edgeParam z.2) z.1.1,
        h z.1.1 (edgeParam z.2) z.1.2⟩
      naturality := fun L L' f ↦ by
        ext z
        refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
        exact congrArg (fun t : I ↦ v (t, _)) (DFunLike.congr_fun (edgeParam_map f z.2) p.2) }
  refine HomotopyClass.mk_eq_of_homotopy
    { h := H
      h₀ := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      h₁ := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_deformMap v hv d) L) z.1
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_deformMap v hv d) L) z.1

/-- **Deformation into a smaller class.** A deformation of the values that starts at the
identity, keeps both of two nested subdiagrams and ends with the larger in the smaller makes their
inclusion a weak equivalence. -/
theorem isWeakEquivalence_homOfLE_of_deformation {A B : Local.Sub (fieldBord D)} (hAB : A ≤ B)
    {v : C(I × D.Value, D.Value)}
    {hv : ∀ t W x, D.IsAdmissible W x → D.IsAdmissible W (atTime v t x)}
    (hA : DeformsInto v hv A A) (hB : DeformsInto v hv B B) (h₀ : ∀ x, atTime v 0 x = x)
    (h₁ : Local.Sub.MapsInto (fieldBordMap (atTime v 1) (hv 1)) B A) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hAB).app d) := by
  have key : ∀ (S : Local.Sub (fieldBord D)) (h : DeformsInto v hv S S),
      (Local.Sub.restrictMap (fieldBordMap (atTime v 0) (hv 0)) S S (h.mapsInto 0)).app d = 𝟙 _ :=
    fun S h ↦ by
      ext L z
      exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ h₀ _)
  refine isWeakEquivalence_of_homotopyInverse _
    ((Local.Sub.restrictMap (fieldBordMap (atTime v 1) (hv 1)) B A h₁).app d) ?_ ?_
  · refine Eq.trans ?_ ((homotopyClass_restrictMap_eq hA d).symm.trans
      (congrArg HomotopyClass.mk (key A hA)))
    rfl
  · refine Eq.trans ?_ ((homotopyClass_restrictMap_eq hB d).symm.trans
      (congrArg HomotopyClass.mk (key B hB)))
    rfl

end CobordismSingularities.Collar
