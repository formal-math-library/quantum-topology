import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerInduction
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Diagonal

/-!
# Powers of a smooth curve and the graphs of the tautological point

Let `X` be a connected separated smooth curve over an algebraically closed field.  Its powers and
the products `X × X^I` are integral, and on `X × X^I` the complement of the graphs of the
tautological point is not empty: on the slice through a rational point `p` of `X^I` it is the
complement of the coordinates of `p`.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.isIntegral_power`, `isIntegral_tensor_power`.
* `AlgebraicGeometry.BeilinsonDrinfeld.isLocallyNoetherian_power`,
  `isLocallyNoetherian_tensor_power`.
* `AlgebraicGeometry.BeilinsonDrinfeld.mem_preimage_slice_offGraphs_iff`: the slices.
* `AlgebraicGeometry.BeilinsonDrinfeld.nonempty_offGraphs_id`: the complement is not empty.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]

/-- On the slice through a rational point `p` of `X^I` the complement of the graphs of the
tautological point consists of the points which are no coordinate of `p`. -/
theorem mem_preimage_slice_offGraphs_iff [IsSeparated X.hom] (p : 𝟙_ _ ⟶ power X I) {z : X.left}
    (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    z ∈ (lift (𝟙 X) (toUnit X ≫ p)).left ⁻¹ᵁ offGraphs (𝟙 (power X I)) ↔
      ∀ i, z ≠ (coord p i).left w := by
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  let σ : X ⟶ X ⊗ 𝟙_ _ := lift (𝟙 X) (toUnit X)
  have hfac : lift (𝟙 X) (toUnit X ≫ p) = σ ≫ X ◁ p := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [σ]
  have hgraph : ∀ i, graph (coord p i) = coord p i ≫ σ := fun i => by
    apply CartesianMonoidalCategory.hom_ext <;> simp [σ, graph]
  have hinj : ∀ a : X.left, (fst X (𝟙_ _)).left (σ.left a) = a := fun a =>
    congrArg (fun φ : X ⟶ X => φ.left a) (lift_fst (𝟙 X) (toUnit X))
  let := Fintype.ofFinite I
  have hpre : (X ◁ p).left ⁻¹ᵁ offGraphs (𝟙 (power X I)) = offGraphs p := by
    rw [offGraphs, offGraphs, ClassicalLanglands.preimage_graphsComplementOpens]
    exact congrArg ClassicalLanglands.graphsComplementOpens
      (funext fun i => by rw [← coord_comp, Category.comp_id])
  rw [hfac]
  change σ.left z ∈ (X ◁ p).left ⁻¹ᵁ offGraphs (𝟙 (power X I)) ↔ _
  rw [hpre, mem_offGraphs]
  refine forall_congr' fun i => not_congr ?_
  rw [hgraph i]
  constructor
  · rintro ⟨w', hw'⟩
    obtain rfl := Subsingleton.elim w w'
    have := congrArg (fst X (𝟙_ _)).left hw'
    change (fst X (𝟙_ _)).left (σ.left ((coord p i).left w)) = _ at this
    rw [hinj, hinj] at this
    exact this.symm
  · rintro rfl
    exact ⟨w, rfl⟩

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- The powers of a connected smooth curve are smooth and connected. -/
theorem smooth_and_connectedSpace_power :
    Smooth (power X I).hom ∧ ConnectedSpace (power X I).left := by
  have hX := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  refine power_induction (P := fun T : Over _ => Smooth T.hom ∧ ConnectedSpace T.left)
    (fun {a b} e h => ?_) ?_ (fun {T} h => ?_) I
  · have := h.1
    have := h.2
    let el : a.left ≅ b.left := (Over.forget _).mapIso e
    have hb : b.hom = el.inv ≫ a.hom := (Over.w e.inv).symm
    exact ⟨hb ▸ inferInstance, el.hom.homeomorph.surjective.connectedSpace el.hom.homeomorph.continuous⟩
  · exact ⟨inferInstanceAs (Smooth (𝟙 (Spec (CommRingCat.of k)))),
      inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of k)))⟩
  · have := h.1
    have := h.2
    exact ⟨inferInstanceAs (Smooth (pullback.fst X.hom T.hom ≫ X.hom)),
      connectedSpace_pullback_of_isAlgClosed X.hom T.hom⟩

/-- The powers of a connected smooth curve are integral. -/
theorem isIntegral_power : IsIntegral (power X I).left := by
  obtain ⟨_, _⟩ := smooth_and_connectedSpace_power (X := X) (I := I)
  have := LocallyOfFiniteType.isLocallyNoetherian (power X I).hom
  exact Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk
    (Scheme.isDomain_stalk_of_smooth (power X I).hom)

/-- The product of a connected smooth curve with one of its powers is integral. -/
theorem isIntegral_tensor_power : IsIntegral (X ⊗ power X I).left := by
  obtain ⟨_, _⟩ := smooth_and_connectedSpace_power (X := X) (I := I)
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  exact isIntegral_pullback_of_smooth X.hom (power X I).hom

omit [IsAlgClosed k] [ConnectedSpace X.left] in
/-- The product of a smooth curve with one of its powers is locally Noetherian. -/
theorem isLocallyNoetherian_tensor_power : IsLocallyNoetherian (X ⊗ power X I).left := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : LocallyOfFiniteType (power X I).hom :=
    power_induction (P := fun T : Over _ => LocallyOfFiniteType T.hom)
      (fun {a b} e h => by
        have := h
        have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
        exact (Over.w e.inv) ▸ (inferInstance : LocallyOfFiniteType (e.inv.left ≫ a.hom)))
      (inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k)))))
      (fun {T} h => inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom T.hom ≫ X.hom))) I
  have : LocallyOfFiniteType (X ⊗ power X I).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom (power X I).hom ≫ X.hom))
  exact LocallyOfFiniteType.isLocallyNoetherian (X ⊗ power X I).hom

/-- The powers of a connected smooth curve are locally Noetherian. -/
theorem isLocallyNoetherian_power : IsLocallyNoetherian (power X I).left := by
  obtain ⟨_, _⟩ := smooth_and_connectedSpace_power (X := X) (I := I)
  exact LocallyOfFiniteType.isLocallyNoetherian (power X I).hom

/-- The complement of the graphs of the tautological point is not empty. -/
theorem nonempty_offGraphs_id [IsSeparated X.hom] :
    (offGraphs (𝟙 (power X I)) : Set (X ⊗ power X I).left).Nonempty := by
  have := ClassicalLanglands.CurveBridge.nontrivial_space X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := X.left) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  obtain ⟨z, hz⟩ := exists_ne x
  let a : 𝟙_ _ ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
    (pointOfClosedPoint_comp X.hom x hx)
  let w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  refine ⟨(lift (𝟙 X) (toUnit X ≫ tuple fun _ : I => a)).left z,
    (mem_preimage_slice_offGraphs_iff (tuple fun _ : I => a) (z := z) w).2 fun i => ?_⟩
  rw [coord_tuple]
  exact fun h => hz (h.trans (pointOfClosedPoint_apply X.hom x hx _))

end AlgebraicGeometry.BeilinsonDrinfeld
