import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.InfinityCat.RightExact
import Canon.Lemmas.CategoryTheory.IdempotentColimit
import Canon.Lemmas.CategoryTheory.NonemptyProdNat
import Canon.Lemmas.InfinityCat.FiniteColimit
import Canon.Lemmas.InfinityCat.FiniteColimitsNerve
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.CoconeApexFixed
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Lemmas.SSet.NerveOp
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

namespace ExactFunctorSanity

variable {X : SSet.{u}}

/-- Two maps into a product of terminal simplicial sets agree. -/
theorem hom_ext_tensor_of_isTerminal {A B W : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B)
    (a b : W ⟶ A ⊗ B) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun W => lift (hA.from W) (hB.from W))
    (fun _ _ => hom_ext_tensor_of_isTerminal hA hB _ _)

/-- A pullback of terminal simplicial sets over a product of terminal ones is terminal. -/
noncomputable def isTerminalPullback {P Q A B : SSet.{u}} (f : P ⟶ A ⊗ B) (g : Q ⟶ A ⊗ B)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun W => pullback.lift (hP.from W) (hQ.from W) (hom_ext_tensor_of_isTerminal hA hB _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- Exponentials of a terminal simplicial set are terminal. -/
noncomputable def isTerminalIhom (hX : IsTerminal X) (K : SSet.{u}) :
    IsTerminal ((ihom K).obj X) :=
  hX.isTerminalObj (ihom K) X

/-- A terminal simplicial set has a vertex. -/
noncomputable def vertexOfIsTerminal (hX : IsTerminal X) : X _⦋0⦌ :=
  yonedaEquiv (hX.from Δ[0])

/-- The path spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminalHomSpace (hX : IsTerminal X) (a b : X _⦋0⦌) :
    IsTerminal (homSpace X a b) :=
  isTerminalPullback _ _ (isTerminalIhom hX _) stdSimplex.isTerminalObj₀ hX hX

/-- A map to the point from a terminal simplicial set is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal (hX : IsTerminal X) :
    trivialFibrations (toUnit X) :=
  have := isIso_of_isTerminal hX isTerminalTensorUnit (toUnit X)
  MorphismProperty.rlp_of_isIso _ _

/-- Cocone spaces in a terminal simplicial set are terminal. -/
noncomputable def isTerminalCoconeSpace (hX : IsTerminal X) {K : SSet.{u}} (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom (isTerminalIhom hX _) _) hX
    (isTerminalIhom (isTerminalIhom hX _) _) (isTerminalIhom (isTerminalIhom hX _) _)

/-- Every vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_isTerminal (hX : IsTerminal X) (v : X _⦋0⦌) : IsHomInitial X v :=
  fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX v w)

/-- The opposite of a terminal simplicial set is terminal. -/
noncomputable def isTerminalOp (hX : IsTerminal X) : IsTerminal X.op :=
  hX.isTerminalObj opEquivalence.functor X

/-- A terminal simplicial set is a quasi-category. -/
theorem quasicategory_of_isTerminal (hX : IsTerminal X) : Quasicategory X :=
  ⟨by intros; exact ⟨hX.from _, hX.hom_ext _ _⟩⟩

/-- A map `f : X ⟶ Y` induces maps of path spaces. -/
noncomputable def homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

instance {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) : IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{u})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

/-- Contractibility (`toUnit` a trivial fibration) is invariant under isomorphism. -/
theorem trivialFibrations_toUnit_of_iso {H H' : SSet.{u}} (e : H ≅ H')
    (h : trivialFibrations (toUnit H)) : trivialFibrations (toUnit H') := by
  rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- Initial vertices are invariant under isomorphism. -/
theorem IsHomInitial.of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomInitial P v) : IsHomInitial Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  exact trivialFibrations_toUnit_of_iso (asIso (homSpaceMap e.hom v w)) (h w)

/-- An initial vertex has a vertex in every path space out of it. -/
theorem IsHomInitial.nonempty_homSpace {Q : SSet.{u}} {v : Q _⦋0⦌} (hv : IsHomInitial Q v)
    (w : Q _⦋0⦌) : Nonempty ((homSpace Q v w) _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to (homSpace Q v w))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := hv w (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`: evaluate along `Δ¹`. -/
theorem exists_edge_of_homSpace {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

/-- An initial vertex has an edge to every vertex. -/
theorem exists_edge_of_isHomInitial {v : X _⦋0⦌} (hv : IsHomInitial X v) (w : X _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ X.δ 0 e = w :=
  let ⟨h⟩ := IsHomInitial.nonempty_homSpace hv w
  exists_edge_of_homSpace h

/-- `Δ[1]` has no edge from `1` to `0`. -/
theorem not_edge_one_zero (e : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h1 : (Δ[1] : SSet.{u}).δ 1 e = stdSimplex.obj₀Equiv.symm 1)
    (h0 : (Δ[1] : SSet.{u}).δ 0 e = stdSimplex.obj₀Equiv.symm 0) : False := by
  have a : e 0 = 1 := by
    exact congrArg stdSimplex.obj₀Equiv h1
  have b : e 1 = 0 := by
    exact congrArg stdSimplex.obj₀Equiv h0
  have h := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  simp only [a, b] at h
  exact absurd h (by decide)

/-- In a simplicial set whose edges have equal ends, with at least two vertices, no vertex is
initial. -/
theorem not_isHomInitial_of_δ_eq {S : SSet.{u}} (hS : ∀ e : S _⦋1⦌, S.δ 1 e = S.δ 0 e)
    (hne : ∀ v : S _⦋0⦌, ∃ w, v ≠ w) (v : S _⦋0⦌) : ¬ IsHomInitial S v := fun hv =>
  let ⟨w, hvw⟩ := hne v
  let ⟨e, h1, h0⟩ := exists_edge_of_isHomInitial hv w
  hvw (h1.symm.trans ((hS e).trans h0))

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj n) := ⟨fun x => by simpa using x.2⟩

instance (d : ℕ) : emptySSet.{u}.HasDimensionLT d where
  degenerate_eq_top _ _ := Set.eq_univ_of_forall fun x => isEmptyElim x

instance : emptySSet.{u}.Finite :=
  finite_of_hasDimensionLT _ 0 (fun i hi => absurd hi (Nat.not_lt_zero i))

/-- The empty diagram in `X`. -/
noncomputable abbrev emptyDiagram (X : SSet.{u}) : emptySSet.{u} ⟶ X :=
  Subcomplex.isInitialBot.to X

/-- Exponentials out of the empty simplicial set are terminal. -/
noncomputable def isTerminalIhomEmpty (Y : SSet.{u}) : IsTerminal ((ihom emptySSet).obj Y) :=
  IsTerminal.ofIso isTerminalTensorUnit
    (powZero (C := SSet.{u}) (B := Y) Subcomplex.isInitialBot).symm

/-- A cocone on the empty diagram is just its apex. -/
instance {S : SSet.{u}} (p : emptySSet ⟶ S) :
    IsIso (pullback.snd _ _ : coconeSpace p ⟶ S) := by
  have : IsIso (lift ((ihom emptySSet).map (S.evVertex 0))
      ((ihom emptySSet).map (S.evVertex 1))) :=
    isIso_of_isTerminal (isTerminalIhomEmpty _)
      (isTerminalTensor (isTerminalIhomEmpty _) (isTerminalIhomEmpty _)) _
  infer_instance

/-- If `F` sends colimit cocones of the empty diagram to colimit cocones, it sends initial
vertices to initial vertices. -/
theorem isHomInitial_of_mapsToColimit {Y : SSet.{u}} (F : X ⟶ Y) {v : X _⦋0⦌}
    (hv : IsHomInitial X v)
    (h : ∀ c : (coconeSpace (emptyDiagram X)) _⦋0⦌, IsColimitCocone c → MapsToColimit F c) :
    IsHomInitial Y (F.app _ v) := by
  let φ := asIso (pullback.snd _ _ : coconeSpace (emptyDiagram X) ⟶ X)
  have hc : IsColimitCocone (φ.inv.app _ v) := IsHomInitial.of_iso φ.symm hv
  obtain ⟨c', hapex, -, hc'⟩ := h _ hc
  have := IsHomInitial.of_iso (asIso (pullback.snd _ _ : coconeSpace (emptyDiagram X ≫ F) ⟶ Y)) hc'
  change IsHomInitial Y (coconeApex c') at this
  rw [hapex] at this
  convert this using 3
  exact (φ.inv_hom_id_app_apply _ v).symm

/-- The vertex `i` of `Δ[1]`, as a map `Δ[0] ⟶ Δ[1]`. -/
noncomputable abbrev vertexMap (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i)

/-- The discrete simplicial set on two points. -/
abbrev discreteTwo : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

theorem ne_not (b : ULift.{u} Bool) : b ≠ ⟨!b.down⟩ := by
  rcases b with ⟨_ | _⟩ <;> simp

end ExactFunctorSanity

open ExactFunctorSanity

/-- Characterisation (identity): the identity functor is right exact. -/
theorem isRightExact_id (X : SSet.{u}) : SSet.IsRightExact (𝟙 X) := by
  intro K _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩

/-- Non-instance: the vertex `1 : Δ[0] ⟶ Δ[1]` is not right exact; it sends the initial object of
`Δ[0]` (the colimit of the empty diagram) to the terminal, non-initial, vertex of `Δ[1]`. -/
theorem not_isRightExact_vertexMap_one : ¬ SSet.IsRightExact (vertexMap.{u} 1) := by
  intro h
  have hi := isHomInitial_of_mapsToColimit (vertexMap.{u} 1)
    (isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ (yonedaEquiv (𝟙 _)))
    (fun c hc => h _ _ c hc)
  simp only [vertexMap, yonedaEquiv_symm_app_id] at hi
  obtain ⟨e, h1, h0⟩ := exists_edge_of_isHomInitial hi (stdSimplex.obj₀Equiv.symm 0)
  exact not_edge_one_zero e h1 h0

/-- Characterisation (identity): the identity functor is left exact. -/
theorem isLeftExact_id (X : SSet.{u}) : SSet.IsLeftExact (𝟙 X) := by
  unfold SSet.IsLeftExact
  simpa using isRightExact_id X.op

/-- Non-instance: the vertex `0 : Δ[0] ⟶ Δ[1]` does not preserve finite products: it sends the
terminal object of `Δ[0]` (the empty product) to the initial, non-terminal, vertex of `Δ[1]`. -/
theorem not_preservesFiniteProducts_vertexMap_zero :
    ¬ SSet.PreservesFiniteProducts (vertexMap.{u} 0) := by
  intro h
  have hi := isHomInitial_of_mapsToColimit (opFunctor.map (vertexMap.{u} 0))
    (isHomInitial_of_isTerminal (isTerminalOp stdSimplex.isTerminalObj₀)
      (opObjEquiv.symm (yonedaEquiv (𝟙 _)))) (fun c hc => h _ _ c hc)
  rw [opFunctor_map] at hi
  simp only [Equiv.apply_symm_apply, vertexMap, yonedaEquiv_symm_app_id] at hi
  obtain ⟨e, h1, h0⟩ :=
    exists_edge_of_isHomInitial hi (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1))
  rw [op_δ] at h1 h0
  exact not_edge_one_zero (opObjEquiv e) (opObjEquiv.symm.injective h0)
    (opObjEquiv.symm.injective h1)

/-- Non-instance: the vertex `0 : Δ[0] ⟶ Δ[1]` is not left exact (it does not preserve the
terminal object), although it is the inclusion of the initial object. -/
theorem not_isLeftExact_vertexMap_zero : ¬ SSet.IsLeftExact (vertexMap.{u} 0) := by
  intro h
  refine not_preservesFiniteProducts_vertexMap_zero ?_
  intro K _ _ p c hc
  exact h K p c hc

/-- Characterisation (identity): the identity preserves finite products. -/
theorem preservesFiniteProducts_id (X : SSet.{u}) : SSet.PreservesFiniteProducts (𝟙 X) := by
  intro K _ _ p c hc
  have key : ∀ G : _ ⟶ _, G = 𝟙 _ → MapsToColimit G c := by
    rintro G rfl
    rw [MapsToColimit, Category.comp_id]
    exact ⟨c, by simp, rfl, hc⟩
  exact key _ (by simp)

/-- Degenerate case: a terminal simplicial set (the point) admits finite colimits. -/
theorem hasFiniteColimits_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    SSet.HasFiniteColimits X := by
  intro K _ p
  exact ⟨vertexOfIsTerminal (isTerminalCoconeSpace hX p),
    isHomInitial_of_isTerminal (isTerminalCoconeSpace hX p) _⟩

/-- Non-instance: the discrete simplicial set on two points has no initial object, so it does
not admit finite colimits. -/
theorem not_hasFiniteColimits_discreteTwo : ¬ SSet.HasFiniteColimits discreteTwo.{u} := by
  intro h
  obtain ⟨c, hc⟩ := h _ (emptyDiagram discreteTwo.{u})
  exact not_isHomInitial_of_δ_eq (S := discreteTwo.{u}) (fun _ => rfl)
    (fun v => ⟨⟨!v.down⟩, ne_not v⟩) _
    (IsHomInitial.of_iso
      (asIso (pullback.snd _ _ : coconeSpace (emptyDiagram discreteTwo.{u}) ⟶ _)) hc)

/-- Degenerate case: a terminal simplicial set admits finite products. -/
theorem hasFiniteProducts_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    SSet.HasFiniteProducts X := by
  intro K _ _ p
  exact ⟨vertexOfIsTerminal (isTerminalCoconeSpace (isTerminalOp hX) p),
    isHomInitial_of_isTerminal (isTerminalCoconeSpace (isTerminalOp hX) p) _⟩

/-- Non-instance: the discrete simplicial set on two points has no terminal object (the empty
product), so it does not admit finite products. -/
theorem not_hasFiniteProducts_discreteTwo : ¬ SSet.HasFiniteProducts discreteTwo.{u} := by
  intro h
  obtain ⟨c, hc⟩ := h _ (emptyDiagram discreteTwo.{u}.op)
  exact not_isHomInitial_of_δ_eq (S := discreteTwo.{u}.op) (fun _ => rfl)
    (fun v => ⟨opObjEquiv.symm ⟨!(opObjEquiv v).down⟩,
      fun h => ne_not (opObjEquiv v) ((congrArg opObjEquiv h).trans (Equiv.apply_symm_apply _ _))⟩)
    _ (IsHomInitial.of_iso
      (asIso (pullback.snd _ _ : coconeSpace (emptyDiagram discreteTwo.{u}.op) ⟶ _)) hc)

/-- Agreement with HTT Definition 4.4.5.2: the nerve `Idem` of the monoid `(ℤ/2, ·)`, the shape
of the diagrams in `IsIdempotentComplete`, has a single object, and its edge `e` from that object
to itself is a non-identity idempotent (a 2-simplex witnesses `e ∘ e = e`). -/
theorem idem_exists_idempotent_edge :
    ∃ (x : (nerve (SingleObj (ULift.{u} (ZMod 2))) : SSet.{u}) _⦋0⦌)
      (e : (nerve (SingleObj (ULift.{u} (ZMod 2))) : SSet.{u}).Edge x x),
      e ≠ .id x ∧ Nonempty (Edge.CompStruct e e e) := by
  refine ⟨nerveEquiv.symm (SingleObj.star _),
    nerve.edgeMk (ULift.up 0 : SingleObj.star (ULift.{u} (ZMod 2)) ⟶ SingleObj.star _),
    fun h => ?_, (nerve.nonempty_compStruct_iff _ _ _).2 ?_⟩
  · have := congrArg nerve.homEquiv (h.trans (nerve.edgeMk_id _).symm)
    rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, SingleObj.id_as_one] at this
    exact absurd (congrArg ULift.down this) (by decide)
  · show (ULift.up 0 : ULift.{u} (ZMod 2)) * ULift.up 0 = ULift.up 0
    rfl

/-- `Idem`, the nerve of the monoid `(ℤ/2, ·)`, has exactly one vertex. -/
theorem idem_vertex_eq (x y : (nerve (SingleObj (ULift.{u} (ZMod 2))) : SSet.{u}) _⦋0⦌) :
    x = y :=
  nerveEquiv.injective (Subsingleton.elim _ _)

/-- Degenerate case: a terminal simplicial set is idempotent complete. -/
theorem isIdempotentComplete_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    SSet.IsIdempotentComplete X := fun p =>
  ⟨vertexOfIsTerminal (isTerminalCoconeSpace hX p),
    isHomInitial_of_isTerminal (isTerminalCoconeSpace hX p) _⟩

/-- Degenerate case (decided: vacuous): the empty ∞-category is idempotent complete, having no
idempotents. -/
theorem isIdempotentComplete_empty : SSet.IsIdempotentComplete emptySSet.{u} := fun p =>
  isEmptyElim (p.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (SingleObj.star (ULift.{u} (ZMod 2)))))

/-- Instance: the point is an object of `Cat∞^Cart`. -/
theorem exists_catCart_stdSimplex_zero : ∃ X : SSet.CatCart.{u}, X.obj.obj = Δ[0] :=
  ⟨⟨⟨Δ[0], quasicategory_of_isTerminal stdSimplex.isTerminalObj₀,
    hasFiniteProducts_of_isTerminal stdSimplex.isTerminalObj₀⟩⟩, rfl⟩

/-- Non-instance: the discrete ∞-groupoid on two points is not an object of `Cat∞^Cart`. -/
theorem not_exists_catCart_discreteTwo :
    ¬ ∃ X : SSet.CatCart.{u}, X.obj.obj = discreteTwo.{u} := by
  rintro ⟨⟨⟨X, _, hX⟩⟩, hXe⟩
  have hXe' : X = discreteTwo := hXe
  subst hXe'
  exact not_hasFiniteProducts_discreteTwo hX

/-- Instance: the point is an object of `Cat∞^*`. -/
theorem exists_catStar_stdSimplex_zero : ∃ X : SSet.CatStar.{u}, X.obj.obj = Δ[0] :=
  ⟨⟨⟨Δ[0], quasicategory_of_isTerminal stdSimplex.isTerminalObj₀,
    isIdempotentComplete_of_isTerminal stdSimplex.isTerminalObj₀,
    hasFiniteColimits_of_isTerminal stdSimplex.isTerminalObj₀⟩⟩, rfl⟩

/-- Non-instance: the discrete ∞-groupoid on two points is not an object of `Cat∞^*`. -/
theorem not_exists_catStar_discreteTwo :
    ¬ ∃ X : SSet.CatStar.{u}, X.obj.obj = discreteTwo.{u} := by
  rintro ⟨⟨⟨X, _, _, hX⟩⟩, hXe⟩
  have hXe' : X = discreteTwo := hXe
  subst hXe'
  exact not_hasFiniteColimits_discreteTwo hX

/-- Agreement: a filtered object of the nerve of a category `D` is exactly a functor `ℤ ⥤ D`. -/
theorem filteredObject_nerve_equiv (D : Type u) [Category.{u} D] :
    Nonempty (SSet.FilteredObject (nerve D) ≃ (ULift.{u} ℤ ⥤ D)) :=
  ⟨(nerveFunctor.fullyfaithful.homEquiv (X := Cat.of (ULift.{u} ℤ)) (Y := Cat.of D)).symm.trans
    (Functor.equivCatHom _ _).symm⟩

/-- Characterisation: a filtered object `X` has transition edges `X(n) → X(n + 1)`. -/
theorem FilteredObject.nonempty_edge {C : SSet.{u}} (X : SSet.FilteredObject C) (n : ℤ) :
    Nonempty (C.Edge ((X : nerve (ULift.{u} ℤ) ⟶ C).app _ (nerveEquiv.symm (ULift.up n)))
      ((X : nerve (ULift.{u} ℤ) ⟶ C).app _ (nerveEquiv.symm (ULift.up (n + 1))))) :=
  ⟨(nerve.edgeMk (homOfLE (show (ULift.up n : ULift.{u} ℤ) ≤ ULift.up (n + 1) from
    Int.le_add_one le_rfl))).map X⟩

/-- Degenerate case: the empty simplicial set has no filtered object. -/
theorem filteredObject_empty : IsEmpty (SSet.FilteredObject emptySSet.{u}) :=
  ⟨fun X => isEmptyElim ((X : nerve (ULift.{u} ℤ) ⟶ emptySSet).app (Opposite.op ⦋0⦌)
    (nerveEquiv.symm (ULift.up (0 : ℤ))))⟩

/-- Degenerate case: the point has exactly one filtered object. -/
theorem filteredObject_point : Nonempty (Unique (SSet.FilteredObject (Δ[0] : SSet.{u}))) :=
  ⟨{ default := stdSimplex.isTerminalObj₀.from _
     uniq := fun _ => stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩

/-- Instance: the vertex `0 : Δ[0] ⟶ Δ[1]`, the inclusion of the initial object, is right exact:
a colimit of a constant diagram at an initial object is that object. With
`not_isLeftExact_vertexMap_zero`, right exactness does not imply left exactness. -/
theorem isRightExact_vertexMap_zero : SSet.IsRightExact (vertexMap.{u} 0) := by
  intro K _ p c _
  rw [show vertexMap.{u} 0 = const (stdSimplex.obj₀Equiv.symm 0) from yonedaEquiv_symm_zero _]
  exact InitialVertex.mapsToColimit_const_zero c

/-- Instance: the vertex `1 : Δ[0] ⟶ Δ[1]`, the inclusion of the terminal object, is left exact.
With `not_isRightExact_vertexMap_one`, left exactness does not imply right exactness. -/
theorem isLeftExact_vertexMap_one : SSet.IsLeftExact (vertexMap.{u} 1) := by
  intro K _ p c _
  rw [show vertexMap.{u} 1 = const (stdSimplex.obj₀Equiv.symm 1) from yonedaEquiv_symm_zero _,
    opFunctor_map_const, ← InitialVertex.opZero_eq]
  exact InitialVertex.mapsToColimit_const_opZero c

/-- Characterisation: a map of chains `Δ[n] ⟶ Δ[m]` is right exact exactly when it preserves the
least vertex: colimits in a chain are suprema, and a monotone map of chains preserves the
suprema of non-empty finite sets. -/
theorem isRightExact_stdSimplex_iff {n m : ℕ} (F : (Δ[n] : SSet.{u}) ⟶ Δ[m]) :
    SSet.IsRightExact F ↔
      F.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := ChainColimit.exists_isColimitCocone (emptyDiagram (Δ[n] : SSet.{u}))
    exact (ChainColimit.mapsToColimit_iff_of_isEmpty F hc).1 (h _ _ c hc)
  · intro h K _ p c hc
    rcases isEmpty_or_nonempty (K _⦋0⦌) with hK | hK
    · exact (ChainColimit.mapsToColimit_iff_of_isEmpty F hc).2 h
    · exact ChainColimit.mapsToColimit_of_nonempty F hc

/-- Instance: a chain `Δ[n]` admits finite colimits, the suprema of finite sets of vertices. -/
theorem hasFiniteColimits_stdSimplex (n : ℕ) : SSet.HasFiniteColimits (Δ[n] : SSet.{u}) :=
  fun _ _ p => ChainColimit.exists_isColimitCocone p

/-- Characterisation: the nerve of a preorder admits finite colimits exactly when every finite
set has a least upper bound; in particular it then has binary joins and a least element. -/
theorem hasFiniteColimits_nerve_iff {P : Type u} [Preorder P] :
    SSet.HasFiniteColimits (nerve P) ↔ ∀ S : Set P, S.Finite → ∃ a, IsLUB S a := by
  constructor
  · intro h S hS
    obtain ⟨K, hK, p, rfl⟩ := InfinityCat.exists_finite_diagram_nerve S hS
    exact (NerveColimit.exists_isColimitCocone_iff p).1 (h K p)
  · intro h K _ p
    exact (NerveColimit.exists_isColimitCocone_iff p).2 (h _ (Set.finite_range _))

/-- Instance: the nerve of a semilattice with a least element admits finite colimits. -/
theorem hasFiniteColimits_nerve_of_semilatticeSup (P : Type u) [SemilatticeSup P] [OrderBot P] :
    SSet.HasFiniteColimits (nerve P) :=
  hasFiniteColimits_nerve_iff.2 fun S hS => ⟨hS.toFinset.sup id, by
    have h := Finset.isLUB_sup (s := hS.toFinset) (f := (id : P → P))
    rwa [Set.image_id, Set.Finite.coe_toFinset] at h⟩

/-- Non-instance: the proper subsets of a two-point set, ordered by inclusion, have a least
element, the empty set, which is an initial vertex of the nerve; but the two singletons have no
upper bound, so the nerve does not admit finite colimits: an initial object is not enough. -/
theorem exists_isHomInitial_and_not_hasFiniteColimits_nerve :
    (∃ v, IsHomInitial (nerve {s : Set Bool // s ≠ Set.univ}) v) ∧
      ¬ SSet.HasFiniteColimits (nerve {s : Set Bool // s ≠ Set.univ}) := by
  refine ⟨⟨nerveEquiv.symm ⟨∅, Set.empty_ne_univ⟩, fun w => ?_⟩, fun h => ?_⟩
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff _ b).2 (Set.empty_subset _)
  · obtain ⟨a, ha⟩ := hasFiniteColimits_nerve_iff.1 h
      {⟨{false}, fun e => by simpa using Set.ext_iff.1 e true⟩,
        ⟨{true}, fun e => by simpa using Set.ext_iff.1 e false⟩} (Set.toFinite _)
    refine a.2 (Set.eq_univ_of_forall fun b => ?_)
    cases b
    · exact ha.1 (Set.mem_insert _ _) (Set.mem_singleton false)
    · exact ha.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_singleton true)

/-- Non-instance: in the nerve of the integers every finite diagram has a cocone, but there is no
initial object, so it does not admit finite colimits: having cocones is not enough. -/
theorem not_hasFiniteColimits_nerve_int : ¬ SSet.HasFiniteColimits (nerve (ULift.{u} ℤ)) :=
  fun h =>
    let ⟨a, ha⟩ := hasFiniteColimits_nerve_iff.1 h ∅ Set.finite_empty
    absurd (isLUB_empty_iff.1 ha ⟨a.down - 1⟩) (not_le.2 (show a.down - 1 < a.down by omega))

/-- Characterisation: right exact maps compose. -/
theorem isRightExact_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z} (hF : SSet.IsRightExact F)
    (hG : SSet.IsRightExact G) : SSet.IsRightExact (F ≫ G) :=
  fun K _ p c hc => (hF K p c hc).comp fun c' hc' => hG K _ c' hc'

/-- Instance: an isomorphism is right exact. -/
theorem isRightExact_of_isIso {X Y : SSet.{u}} (F : X ⟶ Y) [IsIso F] : SSet.IsRightExact F :=
  fun _ _ _ _ hc => mapsToColimit_of_isIso F hc

/-- Characterisation: the map of nerves induced by a monotone map `g` of preorders is right exact
exactly when `g` carries a least upper bound of a finite set to a least upper bound of its
image: colimits in the nerve of a preorder are least upper bounds. -/
theorem isRightExact_nerveMap_iff_isLUB {P Q : Type u} [Preorder P] [Preorder Q] {g : P → Q}
    (hg : Monotone g) :
    SSet.IsRightExact (nerveMap hg.functor) ↔
      ∀ S : Set P, S.Finite → ∀ a : P, IsLUB S a → IsLUB (g '' S) (g a) := by
  constructor
  · intro h S hS a ha
    obtain ⟨K, hK, p, rfl⟩ := InfinityCat.exists_finite_diagram_nerve S hS
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p a fun k => ha.1 ⟨k, rfl⟩
    have h1 := (mapsToColimit_nerve_iff_isLUB (nerveMap hg.functor) p c).1
      (h K p c ((isColimitCocone_nerve_iff_isLUB p c).2 (hc ▸ ha)))
    change IsLUB (Set.range (g ∘ fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)))
      (g (nerveEquiv (coconeApex c))) at h1
    rwa [hc, Set.range_comp] at h1
  · intro h K _ p c hc
    rw [mapsToColimit_nerve_iff_isLUB]
    change IsLUB (Set.range (g ∘ fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)))
      (g (nerveEquiv (coconeApex c)))
    rw [Set.range_comp]
    exact h _ (Set.finite_range _) _ ((isColimitCocone_nerve_iff_isLUB p c).1 hc)


/-- Agreement: on the maps of nerves of preorders induced by monotone maps, right exactness is
right exactness in the sense of `InfinityCat.IsRightExact`, which asks that colimit cocones of
finite shapes go to colimit cocones in the model of cocones by maps `K ⊗ Δ[1] ⟶ C`. -/
theorem isRightExact_nerveMap_iff_infinityCat {P Q : Type u} [Preorder P] [Preorder Q] {g : P → Q}
    (hg : Monotone g) :
    SSet.IsRightExact (nerveMap hg.functor) ↔ InfinityCat.IsRightExact (nerveMap hg.functor) :=
  (isRightExact_nerveMap_iff_isLUB hg).trans
    (InfinityCat.forall_finite_preservesColimitsOfShape_nerveMap_iff g hg).symm

/-- Characterisation: between semilattices with a least element, the map of nerves induced by a
monotone map `g` is right exact exactly when `g` keeps the least element and binary joins. -/
theorem isRightExact_nerveMap_iff_sup_bot {P Q : Type u} [SemilatticeSup P] [OrderBot P]
    [SemilatticeSup Q] [OrderBot Q] {g : P → Q} (hg : Monotone g) :
    SSet.IsRightExact (nerveMap hg.functor) ↔ g ⊥ = ⊥ ∧ ∀ a b : P, g (a ⊔ b) = g a ⊔ g b :=
  (isRightExact_nerveMap_iff_infinityCat hg).trans
    (InfinityCat.forall_finite_preservesColimitsOfShape_nerveMap_iff_sup_bot g hg)

/-- Non-instance: testing whether a set of truth values is the whole type, a monotone map from
the square of the subsets to the truth values, keeps the least element, so the initial vertex, and
is not right exact: the join of the two singletons is the whole type, while neither is. -/
theorem not_isRightExact_nerveMap_eq_univ (h : Monotone fun s : Set Bool => s = Set.univ) :
    ¬ SSet.IsRightExact (nerveMap h.functor) := by
  rw [isRightExact_nerveMap_iff_sup_bot]
  rintro ⟨-, h2⟩
  rcases (h2 {true} {false}).mp (Set.eq_univ_of_forall fun b => by cases b <;> simp) with h3 | h3
  · exact absurd (h3 ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)
  · exact absurd (h3 ▸ Set.mem_univ true : true ∈ ({false} : Set Bool)) (by simp)

/-- Instance: testing whether a set of truth values has an element, a monotone map from the
square of the subsets to the truth values, is right exact. -/
theorem isRightExact_nerveMap_nonempty (h : Monotone fun s : Set Bool => s.Nonempty) :
    SSet.IsRightExact (nerveMap h.functor) := by
  rw [isRightExact_nerveMap_iff_sup_bot]
  exact ⟨eq_false (by simp), fun a b => propext Set.union_nonempty⟩

/-- Characterisation: left exact maps compose. -/
theorem isLeftExact_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z} (hF : SSet.IsLeftExact F)
    (hG : SSet.IsLeftExact G) : SSet.IsLeftExact (F ≫ G) := by
  unfold SSet.IsLeftExact at hF hG ⊢
  rw [Functor.map_comp]
  exact isRightExact_comp hF hG

/-- Instance: an isomorphism is left exact. -/
theorem isLeftExact_of_isIso {X Y : SSet.{u}} (F : X ⟶ Y) [IsIso F] : SSet.IsLeftExact F :=
  isRightExact_of_isIso (opFunctor.map F)

/-- Characterisation (duality): the map of nerves induced by a monotone map `g` is left exact
exactly when the map of nerves induced by `g` on the dual preorders is right exact: the opposite
of the nerve of a preorder is the nerve of the dual preorder. -/
theorem isLeftExact_nerveMap_iff_isRightExact_dual {P Q : Type u} [Preorder P] [Preorder Q]
    {g : P → Q} (hg : Monotone g) :
    SSet.IsLeftExact (nerveMap hg.functor) ↔ SSet.IsRightExact (nerveMap hg.dual.functor) := by
  have e := opFunctor_map_nerveMap_comp_nerveOpIso_hom hg
  constructor
  · intro h
    rw [show nerveMap hg.dual.functor = (nerveOpIso P).inv ≫
        opFunctor.map (nerveMap hg.functor) ≫ (nerveOpIso Q).hom by
      rw [e, Iso.inv_hom_id_assoc]]
    exact isRightExact_comp (isRightExact_of_isIso _)
      (isRightExact_comp h (isRightExact_of_isIso _))
  · intro h
    unfold SSet.IsLeftExact
    rw [show opFunctor.map (nerveMap hg.functor) = (nerveOpIso P).hom ≫
        nerveMap hg.dual.functor ≫ (nerveOpIso Q).inv by
      rw [← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    exact isRightExact_comp (isRightExact_of_isIso _)
      (isRightExact_comp h (isRightExact_of_isIso _))

/-- Characterisation: the map of nerves induced by a monotone map `g` of preorders is left exact
exactly when `g` carries a greatest lower bound of a finite set to a greatest lower bound of its
image: limits in the nerve of a preorder are greatest lower bounds. -/
theorem isLeftExact_nerveMap_iff_isGLB {P Q : Type u} [Preorder P] [Preorder Q] {g : P → Q}
    (hg : Monotone g) :
    SSet.IsLeftExact (nerveMap hg.functor) ↔
      ∀ S : Set P, S.Finite → ∀ a : P, IsGLB S a → IsGLB (g '' S) (g a) :=
  (isLeftExact_nerveMap_iff_isRightExact_dual hg).trans (isRightExact_nerveMap_iff_isLUB hg.dual)

/-- Characterisation: between semilattices with a greatest element, the map of nerves induced by
a monotone map `g` is left exact exactly when `g` keeps the greatest element and binary meets. -/
theorem isLeftExact_nerveMap_iff_inf_top {P Q : Type u} [SemilatticeInf P] [OrderTop P]
    [SemilatticeInf Q] [OrderTop Q] {g : P → Q} (hg : Monotone g) :
    SSet.IsLeftExact (nerveMap hg.functor) ↔ g ⊤ = ⊤ ∧ ∀ a b : P, g (a ⊓ b) = g a ⊓ g b :=
  (isLeftExact_nerveMap_iff_isRightExact_dual hg).trans
    (isRightExact_nerveMap_iff_sup_bot hg.dual)

/-- Non-instance: testing whether a set of truth values has an element keeps the greatest
element, so the terminal vertex, and is not left exact: the meet of the two singletons is empty,
while both have an element.  With `isRightExact_nerveMap_nonempty`, a right exact map that keeps
the terminal vertex need not be left exact. -/
theorem not_isLeftExact_nerveMap_nonempty (h : Monotone fun s : Set Bool => s.Nonempty) :
    ¬ SSet.IsLeftExact (nerveMap h.functor) := by
  rw [isLeftExact_nerveMap_iff_inf_top]
  rintro ⟨-, h2⟩
  have h3 := h2 {true} {false}
  simp at h3

/-- Instance: testing whether a set of truth values is the whole type is left exact.  With
`not_isRightExact_nerveMap_eq_univ`, a left exact map that keeps the initial vertex need not be
right exact. -/
theorem isLeftExact_nerveMap_eq_univ (h : Monotone fun s : Set Bool => s = Set.univ) :
    SSet.IsLeftExact (nerveMap h.functor) := by
  rw [isLeftExact_nerveMap_iff_inf_top]
  exact ⟨eq_true rfl, fun a b => propext inf_eq_top_iff⟩

/-- Characterisation (the dual of `isRightExact_stdSimplex_iff`, a chain being read as the nerve
of `Fin (n + 1)`): a monotone map of chains is left exact exactly when it keeps the greatest
element. -/
theorem isLeftExact_nerveMap_fin_iff {n m : ℕ} {g : Fin (n + 1) → Fin (m + 1)} (hg : Monotone g) :
    SSet.IsLeftExact (nerveMap hg.functor) ↔ g (Fin.last n) = Fin.last m := by
  rw [isLeftExact_nerveMap_iff_inf_top]
  exact ⟨fun h => h.1, fun h => ⟨h, hg.map_inf⟩⟩

/-- Instance: the nerve of a preorder is idempotent complete: a diagram of the shape of an
idempotent has a single vertex, which is its colimit. -/
theorem isIdempotentComplete_nerve (P : Type u) [Preorder P] :
    SSet.IsIdempotentComplete (nerve P) := fun p =>
  (NerveColimit.exists_isColimitCocone_iff p).2
    ⟨nerveEquiv (p.app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (SingleObj.star (ULift.{u} (ZMod 2))))), by
      have hk (k : (nerve (SingleObj (ULift.{u} (ZMod 2))) : SSet.{u}) _⦋0⦌) :
          k = nerveEquiv.symm (SingleObj.star _) := nerveEquiv.injective (Subsingleton.elim _ _)
      refine ⟨?_, fun b hb => hb ⟨_, rfl⟩⟩
      rintro _ ⟨k, rfl⟩
      rw [hk k]⟩

/-- Non-instance: the nerve `Idem` of the monoid `(ℤ/2, ·)`, the shape of an idempotent, is not
idempotent complete: its idempotent `0` does not split, and the identity diagram `Idem ⟶ Idem`
has no colimit cocone (a colimit of an identity diagram is a terminal object, and multiplication
by `0` is an endomorphism of every cocone other than the identity). -/
theorem not_isIdempotentComplete_nerve_singleObj_zmod_two :
    ¬ SSet.IsIdempotentComplete (nerve (SingleObj (ULift.{u} (ZMod 2))) : SSet.{u}) := fun h =>
  let ⟨c, hc⟩ := h (nerveMap (𝟭 (SingleObj (ULift.{u} (ZMod 2)))))
  not_isColimitCocone_nerveMap_id_singleObj (ULift.up 0 : ULift.{u} (ZMod 2))
    (fun e => absurd (congrArg ULift.down e) (by decide)) c hc

universe v

/-- Agreement, on the nerves of categories: a map of nerves of categories is right exact
exactly when it is right exact in the sense of `InfinityCat.IsRightExact`, which takes cocones as
maps `K ⊗ Δ[1] ⟶ C` and colimit cocones as strongly initial vertices of the slice under the
diagram.  Between categories that are not preorders a cocone is more than its apex: the image
cocone itself has to be a colimit cocone. -/
theorem isRightExact_nerve_iff_infinityCat {D D' : Type (max u v)} [Category.{v} D]
    [Category.{v} D'] (F : nerve D ⟶ nerve D') :
    SSet.IsRightExact F ↔ InfinityCat.IsRightExact F :=
  forall_mapsToColimit_nerve_iff_infinityCat F

/-- Characterisation, for categories: out of a category with an initial object and pushouts, the
nerve of a functor `G` is right exact exactly when `G` preserves finite colimits in the sense of
Mathlib, that is, carries the colimit cocones of finite diagrams to colimit cocones. -/
theorem isRightExact_nerveMap_iff_preservesFiniteColimits {D D' : Type (max u v)}
    [Category.{v} D] [Category.{v} D'] [HasInitial D] [HasPushouts D] (G : D ⥤ D') :
    SSet.IsRightExact (nerveMap G) ↔ PreservesFiniteColimits G :=
  ⟨fun h => InfinityCat.preservesFiniteColimits_of_forall_finite_preservesColimitsOfShape_nerveMap
      G fun K _ => (isRightExact_nerve_iff_infinityCat (nerveMap G)).1 h K,
    fun _ => (isRightExact_nerve_iff_infinityCat (nerveMap G)).2 fun K _ =>
      InfinityCat.preservesColimitsOfShape_nerveMap_of_preservesFiniteColimits G K⟩

/-- Instance, between categories that are not preorders: the nerve of a left adjoint functor is
right exact. -/
theorem isRightExact_nerveMap_of_isLeftAdjoint {D D' : Type (max u v)} [Category.{v} D]
    [Category.{v} D'] (G : D ⥤ D') [G.IsLeftAdjoint] : SSet.IsRightExact (nerveMap G) :=
  (isRightExact_nerve_iff_infinityCat (nerveMap G)).2 fun K _ =>
    InfinityCat.preservesColimitsOfShape_nerveMap_of_preservesFiniteColimits G K

/-- Instance: the nerve of the functor `X ↦ ℕ × X` on types is right exact. -/
theorem isRightExact_nerveMap_tensorLeft_nat :
    SSet.IsRightExact (nerveMap (tensorLeft (ℕ : Type))) :=
  isRightExact_nerveMap_of_isLeftAdjoint _

/-- Non-instance, between categories that are not preorders: the functor
`X ↦ PLift (Nonempty X) × ℕ` on types carries the empty type to an empty type and a sum `A ⊕ B`
to a type in bijection with the sum of the images, since `ℕ ⊕ ℕ` is in bijection with `ℕ`.  It
keeps these colimits as objects, up to isomorphism, and its nerve is not right exact: the image
of the coproduct cocone of two points has the identity of `ℕ` for both legs, and is no colimit
cocone. -/
theorem not_isRightExact_nerveMap_nonemptyProdNat :
    (∀ X : Type, nonemptyProdNat.obj X = (PLift (Nonempty X) × ℕ)) ∧
      IsEmpty (nonemptyProdNat.obj PEmpty) ∧
      (∀ A B : Type, Nonempty (nonemptyProdNat.obj (A ⊕ B) ≃
        nonemptyProdNat.obj A ⊕ nonemptyProdNat.obj B)) ∧
      ¬ SSet.IsRightExact (nerveMap nonemptyProdNat) :=
  ⟨fun _ => rfl, isEmpty_nonemptyProdNat_obj_pempty, nonempty_nonemptyProdNat_obj_sum_equiv,
    fun h => not_preservesFiniteColimits_nonemptyProdNat
      ((isRightExact_nerveMap_iff_preservesFiniteColimits nonemptyProdNat).1 h)⟩

/-- Agreement with Mathlib: the nerve of a small category `D` is idempotent complete exactly when
every idempotent of `D` splits.  A diagram of the shape of an idempotent in the nerve of `D` is an
idempotent of `D`, and a colimit cocone of it is a splitting. -/
theorem isIdempotentComplete_nerve_iff (D : Type) [SmallCategory D] :
    SSet.IsIdempotentComplete (nerve D) ↔ CategoryTheory.IsIdempotentComplete D := by
  rw [← hasColimitsOfShape_singleObj_zmod_two_iff.{0},
    ← InfinityCat.hasColimitsOfShape_nerve_nerve_iff]
  exact forall_congr' fun p => exists_isColimitCocone_nerve_iff_exists_infinityCat p

/-- Instance with an idempotent other than an identity: the idempotent completion of the monoid
`(ℤ/2, ·)` is the category of a retract.  On its object `(⋆, 1)` the morphism `0` is an idempotent
other than the identity, and it splits through the object `(⋆, 0)`; the nerve is idempotent
complete. -/
theorem isIdempotentComplete_nerve_karoubi_singleObj_zmod_two :
    SSet.IsIdempotentComplete (nerve (Idempotents.Karoubi (SingleObj (ZMod 2)))) ∧
      ∃ (X : Idempotents.Karoubi (SingleObj (ZMod 2))) (e : X ⟶ X), e ≫ e = e ∧ e ≠ 𝟙 X := by
  refine ⟨(isIdempotentComplete_nerve_iff _).2 inferInstance,
    ⟨SingleObj.star _, (1 : ZMod 2), rfl⟩, ⟨(0 : ZMod 2), rfl⟩, Idempotents.Karoubi.hom_ext _ _ rfl,
    fun h => ?_⟩
  exact absurd (congrArg Idempotents.Karoubi.Hom.f h) (show (0 : ZMod 2) ≠ 1 by decide)

/-- Agreement with Mathlib: the nerve of a category admits finite colimits exactly when the
category has finite colimits; no thinness is assumed. -/
theorem hasFiniteColimits_nerve_iff_hasFiniteColimits {D : Type (max u v)} [Category.{v} D] :
    SSet.HasFiniteColimits (nerve D) ↔ Limits.HasFiniteColimits D := by
  rw [← InfinityCat.forall_finite_hasColimitsOfShape_nerve_iff.{v, u}]
  exact forall_congr' fun K => ⟨fun h _ p =>
      (exists_isColimitCocone_nerve_iff_exists_infinityCat p).1 (h p),
    fun h _ p => (exists_isColimitCocone_nerve_iff_exists_infinityCat p).2 (h p)⟩

/-- Instance, from a category that is not a preorder: the nerve of the category of types admits
finite colimits. -/
theorem hasFiniteColimits_nerve_types : SSet.HasFiniteColimits (nerve Type) :=
  hasFiniteColimits_nerve_iff_hasFiniteColimits.{1, 0}.2 inferInstance

/-- Non-instance, from a category that is not a preorder: the category with one object whose
arrows are the natural numbers under addition has no initial object, as its object has an
endomorphism other than the identity, so its nerve does not admit finite colimits. -/
theorem not_hasFiniteColimits_nerve_singleObj_nat :
    ¬ SSet.HasFiniteColimits (nerve (SingleObj (Multiplicative ℕ))) := fun h => by
  have := hasFiniteColimits_nerve_iff_hasFiniteColimits.{0, 0}.1 h
  have h' : (1 : Multiplicative ℕ) = Multiplicative.ofAdd 1 :=
    (initialIsInitial (C := SingleObj (Multiplicative ℕ))).hom_ext (Y := SingleObj.star _)
      (1 : Multiplicative ℕ) (Multiplicative.ofAdd 1)
  exact absurd (congrArg Multiplicative.toAdd h') (by simp)

end SSet
