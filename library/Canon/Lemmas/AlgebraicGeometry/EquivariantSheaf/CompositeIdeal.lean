/-
The ideal of a composite of two correspondences.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic

/-!
# The ideal of a composite of two correspondences

The pullbacks to `Y × (X × Z)` of the ideals of subschemes of `X × Y` and of `Y × Z` sum to the
ideal of the composite, on which the convolution of their structure sheaves is supported.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.compositeIdeal`, with `res_mem_compositeIdeal` and
  `hasComponents_compositeIdeal`.
* `GradedRingDiagram.Map.proj₁₂_app_comp_fst`, `proj₁₂_app_comp_snd`, `proj₂₃_app_comp_fst`,
  `proj₂₃_app_comp_snd`.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R)

/-- The sum of the pulled back ideals of two correspondences. -/
def compositeIdeal (I : ∀ U, Ideal ((X.prod Y).ring U)) (J : ∀ U, Ideal ((Y.prod Z).ring U))
    (U : {s : Finset ι // s.Nonempty} × P × R) : Ideal ((Y.prod (X.prod Z)).ring U) :=
  (I ((Map.proj₁₂ X Y Z).base U)).map ((Map.proj₁₂ X Y Z).app U).toRingHom ⊔
    (J ((Map.proj₂₃ X Y Z).base U)).map ((Map.proj₂₃ X Y Z).app U).toRingHom

variable {X Y Z} {I : ∀ U, Ideal ((X.prod Y).ring U)} {J : ∀ U, Ideal ((Y.prod Z).ring U)}

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- Restriction keeps these ideals. -/
theorem res_mem_compositeIdeal (hI : ∀ {U V} (h : U ≤ V), ∀ x ∈ I U, (X.prod Y).res h x ∈ I V)
    (hJ : ∀ {U V} (h : U ≤ V), ∀ x ∈ J U, (Y.prod Z).res h x ∈ J V)
    {U V : {s : Finset ι // s.Nonempty} × P × R} (h : U ≤ V) :
    ∀ x ∈ compositeIdeal X Y Z I J U,
      (Y.prod (X.prod Z)).res h x ∈ compositeIdeal X Y Z I J V := by
  intro x hx
  refine (sup_le (c := (compositeIdeal X Y Z I J V).comap
    ((Y.prod (X.prod Z)).res h).toRingHom) (Ideal.map_le_iff_le_comap.2 fun y hy => ?_)
    (Ideal.map_le_iff_le_comap.2 fun y hy => ?_)) hx
  · show (Y.prod (X.prod Z)).res h ((Map.proj₁₂ X Y Z).app U y) ∈ compositeIdeal X Y Z I J V
    rw [(Map.proj₁₂ X Y Z).natural]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hI _ y hy))
  · show (Y.prod (X.prod Z)).res h ((Map.proj₂₃ X Y Z).app U y) ∈ compositeIdeal X Y Z I J V
    rw [(Map.proj₂₃ X Y Z).natural]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (hJ _ y hy))

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- They contain the parts of pure weight of their elements when the two do. -/
theorem hasComponents_compositeIdeal (hI : ∀ U, HasComponents (I U))
    (hJ : ∀ U, HasComponents (J U)) (U : {s : Finset ι // s.Nonempty} × P × R) :
    HasComponents (compositeIdeal X Y Z I J U) :=
  ((hI _).map (Map.proj₁₂ X Y Z)).sup ((hJ _).map (Map.proj₂₃ X Y Z))

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- The functions of the middle factor through the first projection. -/
theorem Map.proj₁₂_app_comp_snd (U : {s : Finset ι // s.Nonempty} × P × R) :
    ((Map.proj₁₂ X Y Z).app U).comp ((Map.snd X Y).app ((Map.proj₁₂ X Y Z).base U)) =
      (Map.fst Y (X.prod Z)).app U :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ fun _ _ => Commute.all _ _

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- The functions of the middle factor through the second projection. -/
theorem Map.proj₂₃_app_comp_fst (U : {s : Finset ι // s.Nonempty} × P × R) :
    ((Map.proj₂₃ X Y Z).app U).comp ((Map.fst Y Z).app ((Map.proj₂₃ X Y Z).base U)) =
      (Map.fst Y (X.prod Z)).app U :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- The functions of the first outer factor through the first projection. -/
theorem Map.proj₁₂_app_comp_fst (U : {s : Finset ι // s.Nonempty} × P × R) :
    ((Map.proj₁₂ X Y Z).app U).comp ((Map.fst X Y).app ((Map.proj₁₂ X Y Z).base U)) =
      ((Map.snd Y (X.prod Z)).app U).comp ((Map.fst X Z).app U.2) :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- The functions of the last outer factor through the second projection. -/
theorem Map.proj₂₃_app_comp_snd (U : {s : Finset ι // s.Nonempty} × P × R) :
    ((Map.proj₂₃ X Y Z).app U).comp ((Map.snd Y Z).app ((Map.proj₂₃ X Y Z).base U)) =
      ((Map.snd Y (X.prod Z)).app U).comp ((Map.snd X Z).app U.2) :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ fun _ _ => Commute.all _ _

end AlgebraicGeometry.GradedRingDiagram

end
