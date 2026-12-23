import Canon.Export.TQFT.BordismReflTransGenIsSurgeryAlong.Statements
import Canon.Bridge.Proofs.Export.TQFT.SurgeryChain
import Canon.Bridge.Proofs.Export.TQFT.SurgeryRelBoundary

/-!
# Proof that fillings of a surface are connected by surgeries in the interior
-/

open scoped Manifold ContDiff

namespace Export

/-- Two connected fillings of a non-empty surface differ by surgeries relative to the boundary.

Route: the older `Canon.Bordism.reflTransGen_isSurgeryAlong`, applied to the copies of the
fillings with the empty surface as source (`Export.reflTransGen_isSurgeryAlong_toOther`).  Each
step is read back by `Export.exists_isSurgeryRelBoundary_of_toOther`: tubes on `S¹ × ℂ` become
solid tori on `ℝ × ℂ`, and the new solid tori are run backwards, as the two gluing conventions
differ by that sign. -/
theorem reflTransGen_isSurgeryRelBoundary_proved {E S : BordismB.ClosedOrientedManifold 2}
    [IsEmpty E.carrier] [Nonempty S.carrier] (W W' : BordismB E S)
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier] :
    Relation.ReflTransGen
      (fun V V' : BordismB E S =>
        ConnectedSpace V.carrier ∧ ConnectedSpace V'.carrier ∧
        ∃ (n : ℕ) (κ : Fin n → ℝ × ℂ → V.carrier) (f : V.carrier → V'.carrier)
          (ν : Fin n → ℝ × ℂ → V'.carrier), IsSurgeryRelBoundary V V' κ f ν) W W' :=
  Relation.ReflTransGen.mono
    (fun _ _ ⟨hV, hV', n, _, _, _, h⟩ =>
      ⟨hV, hV', n, exists_isSurgeryRelBoundary_of_toOther h⟩) _ _
    (reflTransGen_isSurgeryAlong_toOther W W')

end Export
