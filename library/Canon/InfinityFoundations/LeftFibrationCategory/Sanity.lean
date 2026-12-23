import Canon.InfinityCat.CoherentNerve
import Canon.InfinityFoundations.LeftFibrationCategory
import Canon.InfinityFoundations.LeftFibrationNerve.Sanity
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityFoundations.LeftFibrationFibre

/-!
# Tests of the functoriality of the ∞-category of left fibrations

Pullback is the fibre product, the fibre at a vertex is the simplices over the vertex, and over a
point `LFib` is isomorphic to the ∞-category of spaces.  The arrows out of an object `x` of an
∞-category are a left fibration whose fibre at `y` is the space of maps from `x` to `y`.
-/

namespace InfinityFoundations

namespace LeftFibrationTests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite Limits HomotopicalAlgebra SSet SSet.modelCategoryQuillen

variable {S T : SSet.{u}}

/-! ### Pullback and fibres -/

variable (f : T ⟶ S)

/-- Pullback sends the vertex of `X` to the vertex of `X ×_S T`. -/
theorem leftFibrationPullback_vertex (X : SSet.LFib S) :
    fibrationOf ((leftFibrationPullback f).app _ (vertex X)) =
      ⟨pullbackOver f X.obj, leftFibrations_pullbackOver f X.property⟩ :=
  rfl

/-- The pullback is a fibre product: maps into it are pairs of maps that agree in `S`. -/
theorem isPullback_pullbackOver (X : Over S) :
    IsPullback ((fibreProduct f X).ι ≫ fst X.left T) (pullbackOver f X).hom X.hom f :=
  InfinityFoundations.isPullback_pullbackOver f X

/-- On a left fibration the pullback is the value of the pullback functor from all simplicial sets
over `S` to those over `T`. -/
theorem nonempty_leftFibrationPullback_iso_pullback (X : SSet.LFib S) :
    Nonempty ((fibrationOf ((leftFibrationPullback f).app _ (vertex X))).obj ≅
      (Over.pullback f).obj X.obj) :=
  ⟨Over.isoMk (isPullback_pullbackOver f X.obj).isoPullback
    (isPullback_pullbackOver f X.obj).isoPullback_hom_snd⟩

/-- Pulling back along an identity gives an isomorphic left fibration. -/
theorem nonempty_pullbackOver_id_iso (X : Over S) : Nonempty (pullbackOver (𝟙 S) X ≅ X) := by
  have h : IsIso ((fibreProduct (𝟙 S) X).ι ≫ fst X.left S) :=
    (isPullback_pullbackOver (𝟙 S) X).isIso_fst_of_isIso
  exact ⟨Over.isoMk (@asIso _ _ _ _ ((fibreProduct (𝟙 S) X).ι ≫ fst X.left S) h)
    ((isPullback_pullbackOver (𝟙 S) X).w.trans (Category.comp_id _))⟩

/-- The simplices of the fibre at `s` are the simplices of the total space over `s`. -/
theorem exists_fibre_simplices_equiv (X : SSet.LFib S) (s : S _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((EnrichedFunctor.obj ((leftFibrationFibre s).app _ (vertex X)) ⟨⟨0⟩⟩).obj.obj n ≃
      {x : X.obj.left.obj n // X.obj.hom.app n x = (SSet.const s : Δ[0] ⟶ S).app n
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))}) :=
  ⟨{toFun p := ⟨p.1.1, p.2.trans (congrArg _ (stdSimplex.objEquiv.injective
        (Subsingleton.elim _ _)))⟩
    invFun x := ⟨(x.1, _), x.2⟩
    left_inv _ := Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective
      (Subsingleton.elim _ _)))
    right_inv _ := rfl }⟩

/-- Pullback carries the edge of a map `g` to the edge of the map `(x, t) ↦ (g x, t)`. -/
theorem leftFibrationPullback_edge {X Y : SSet.LFib S} (g : X ⟶ Y) :
    ∃ g' : (⟨pullbackOver f X.obj, leftFibrations_pullbackOver f X.property⟩ : SSet.LFib T) ⟶
        ⟨pullbackOver f Y.obj, leftFibrations_pullbackOver f Y.property⟩,
      (leftFibrationPullback f).app _ (edge g) = edge g' ∧
        g'.hom.left ≫ (fibreProduct f Y.obj).ι ≫ fst _ _ =
          (fibreProduct f X.obj).ι ≫ fst _ _ ≫ g.hom.left := by
  refine ⟨(CoherentNerve.underlying (pullbackEnrichedFunctor f)).map g, ?_, ?_⟩
  · have key : (CoherentNerve.underlying (EnrichedFunctor.comp SSet
          (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ g))
          (pullbackEnrichedFunctor f))).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        (CoherentNerve.underlying (pullbackEnrichedFunctor f)).map g := by
      rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_ofOrderFunctor_map_edgePath]
      rfl
    change EnrichedFunctor.comp SSet
        (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ g))
        (pullbackEnrichedFunctor f) = _
    exact (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans
      (congrArg (fun h ↦ CoherentNerve.ofOrderFunctor
        (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ h)) key)
  · rw [CoherentNerve.underlying_map]
    ext n p
    rfl

/-- The fibre at `s` of the projection `S × K ⟶ S` is `K`. -/
theorem exists_trivialBundle_fibre_equiv (K : SSet.{u}) [SSet.KanComplex K] (s : S _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) :
    Nonempty ((EnrichedFunctor.obj ((leftFibrationFibre s).app _ (vertex (trivialBundle S K)))
      ⟨⟨0⟩⟩).obj.obj n ≃ K.obj n) :=
  ⟨{toFun p := p.1.1.2
    invFun x := ⟨(((SSet.const s : Δ[0] ⟶ S).app n (stdSimplex.objEquiv.symm
        (SimplexCategory.const _ _ 0)), x), stdSimplex.objEquiv.symm
          (SimplexCategory.const _ _ 0)), rfl⟩
    left_inv p := Subtype.ext (Prod.ext (Prod.ext ((congrArg _ (stdSimplex.objEquiv.injective
      (Subsingleton.elim _ _))).trans p.2.symm) rfl)
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
    right_inv _ := rfl }⟩

/-- The left fibration of the end of the edge has empty fibre at the start and a point at the
end: the functor attached to it is not constant. -/
theorem endpoint_fibres :
    IsEmpty ((EnrichedFunctor.obj ((leftFibrationFibre (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app
      _ (vertex ⟨Over.mk (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]), leftFibrations_endpoint⟩))
        ⟨⟨0⟩⟩).obj _⦋0⦌) ∧
    Nonempty ((EnrichedFunctor.obj ((leftFibrationFibre (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app
      _ (vertex ⟨Over.mk (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]), leftFibrations_endpoint⟩))
        ⟨⟨0⟩⟩).obj _⦋0⦌) := by
  refine ⟨⟨fun p ↦ ?_⟩, ⟨⟨(stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0), ?_⟩⟩⟩
  · have h := congrArg (fun y ↦ (stdSimplex.objEquiv y).toOrderHom (0 : Fin 1)) p.2
    have hl : (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        ((stdSimplex.objEquiv p.1.1).toOrderHom (0 : Fin 1)) = (1 : Fin 2) :=
      congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        (Subsingleton.elim (α := Fin 1) _ 0)
    exact zero_ne_one (α := Fin 2) (h.symm.trans hl)
  · exact stdSimplex.objEquiv.injective (by ext i; rfl)

/-- Pullback gives a fibre product of simplicial sets. -/
theorem exists_isPullback_leftFibrationPullback (S T : SSet.{u}) (f : T ⟶ S)
    (v : (leftFibrationCategory S) _⦋0⦌) :
    ∃ g, IsPullback g (EnrichedFunctor.obj ((leftFibrationPullback f).app _ v) ⟨⟨0⟩⟩).obj.hom
      (EnrichedFunctor.obj v ⟨⟨0⟩⟩).obj.hom f :=
  ⟨_, isPullback_pullbackOver f (fibrationOf v).obj⟩

/-- Some left fibration over the edge has empty fibre at the start and not at the end. -/
theorem exists_empty_and_nonempty_fibre :
    ∃ v : (leftFibrationCategory (Δ[1] : SSet.{u})) _⦋0⦌,
      IsEmpty ((EnrichedFunctor.obj ((leftFibrationFibre
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _ v) ⟨⟨0⟩⟩).obj _⦋0⦌) ∧
      Nonempty ((EnrichedFunctor.obj ((leftFibrationFibre
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ v) ⟨⟨0⟩⟩).obj _⦋0⦌) :=
  ⟨_, endpoint_fibres⟩

/-- Pulling back along a composite is pulling back twice. -/
theorem nonempty_pullbackOver_comp_iso {U : SSet.{u}} (g : U ⟶ T) (X : Over S) :
    Nonempty (pullbackOver (g ≫ f) X ≅ pullbackOver g (pullbackOver f X)) := by
  have h := (isPullback_pullbackOver g (pullbackOver f X)).paste_horiz
    (isPullback_pullbackOver f X)
  exact ⟨Over.isoMk ((isPullback_pullbackOver (g ≫ f) X).isoIsPullback _ _ h)
    ((isPullback_pullbackOver (g ≫ f) X).isoIsPullback_hom_snd _ _ h)⟩

/-- The fibre of a pullback at `t` is the fibre at the image of `t`. -/
theorem exists_pullback_fibre_equiv (X : SSet.LFib S) (t : T _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((EnrichedFunctor.obj ((leftFibrationFibre t).app _
        ((leftFibrationPullback f).app _ (vertex X))) ⟨⟨0⟩⟩).obj.obj n ≃
      (EnrichedFunctor.obj ((leftFibrationFibre (f.app _ t)).app _ (vertex X))
        ⟨⟨0⟩⟩).obj.obj n) :=
  ⟨{toFun p := ⟨(p.1.1.1.1, p.1.2), by
      refine p.1.1.2.trans ((congrArg (f.app n) p.2).trans ?_)
      exact NatTrans.naturality_apply f _ t⟩
    invFun q := ⟨(⟨(q.1.1, (SSet.const t : Δ[0] ⟶ T).app n q.1.2),
      q.2.trans (NatTrans.naturality_apply f _ t).symm⟩, q.1.2), rfl⟩
    left_inv p := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl p.2.symm)) rfl)
    right_inv _ := rfl }⟩

/-! ### The point -/

/-- A Kan complex as a left fibration over the point. -/
def overPoint (K : SSet.{u}) (hK : SSet.KanComplex K) : SSet.LFib (Δ[0] : SSet.{u}) :=
  ⟨Over.mk (stdSimplex.isTerminalObj₀.from K), fun A B i hi ↦ by
    cases hi with
    | intro j hj =>
      refine ⟨fun {a b} sq ↦ ?_⟩
      obtain ⟨k, hk⟩ := @KanComplex.hornFilling K hK _ _ a
      exact ⟨⟨⟨k, hk.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩

/-- The simplicial functor from Kan complexes to left fibrations over the point. -/
def ofKanEnrichedFunctor : EnrichedFunctor SSet.{u}
    (ObjectProperty.FullSubcategory (SSet.KanComplex : ObjectProperty SSet.{u}))
    (SSet.LFib (Δ[0] : SSet.{u})) where
  obj K := overPoint K.obj K.property
  map K L := Subfunctor.lift (𝟙 (sHom K.obj L.obj)) (by
    rintro n σ - m θ
    ext x
    exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  map_id K := by
    ext n x
    rfl
  map_comp K L M := by
    ext n x
    rfl

/-- Forgetting and reading back a left fibration over the point changes nothing. -/
theorem point_comp_ofKan :
    EnrichedFunctor.comp SSet pointEnrichedFunctor.{u} ofKanEnrichedFunctor =
      EnrichedFunctor.id SSet (SSet.LFib (Δ[0] : SSet.{u})) := by
  have h : ∀ X : SSet.LFib (Δ[0] : SSet.{u}),
      ofKanEnrichedFunctor.obj (pointEnrichedFunctor.obj X) = X := by
    rintro ⟨⟨X, ⟨⟨⟩⟩, p⟩, hp⟩
    obtain rfl : p = stdSimplex.isTerminalObj₀.from X := stdSimplex.isTerminalObj₀.hom_ext _ _
    rfl
  refine EnrichedFunctor.ext _ h (fun X Y ↦ ?_)
  obtain ⟨⟨X, ⟨⟨⟩⟩, p⟩, hp⟩ := X
  obtain ⟨⟨Y, ⟨⟨⟩⟩, q⟩, hq⟩ := Y
  obtain rfl : p = stdSimplex.isTerminalObj₀.from X := stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain rfl : q = stdSimplex.isTerminalObj₀.from Y := stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (Category.comp_id _).trans ?_
  rfl

/-- Over a point, `LFib` is isomorphic to the ∞-category of spaces. -/
theorem isIso_pointLeftFibrationsToSpaces : IsIso pointLeftFibrationsToSpaces.{u} := by
  refine ⟨⟨{ app _ := ↾fun σ ↦ EnrichedFunctor.comp SSet σ ofKanEnrichedFunctor
             naturality _ _ _ := rfl }, ?_, ?_⟩⟩
  · ext n σ
    exact congrArg (EnrichedFunctor.comp SSet σ) point_comp_ofKan |>.trans rfl
  · ext n σ
    refine EnrichedFunctor.ext _ (fun i ↦ rfl) (fun i j ↦ ?_)
    refine (Category.comp_id _).trans ?_
    rfl

/-- A Kan complex, read over the point, is sent to itself. -/
theorem pointLeftFibrationsToSpaces_overPoint (K : SSet.{u}) (hK : SSet.KanComplex K) :
    (EnrichedFunctor.obj (pointLeftFibrationsToSpaces.app _ (vertex (overPoint K hK)))
      ⟨⟨0⟩⟩).obj = K :=
  rfl

/-! ### The fibres of a left fibration -/

/-- The fibre of a left fibration at a vertex, as `leftFibrationFibre` gives it. -/
noncomputable abbrev fibre (X : SSet.LFib S) (s : S _⦋0⦌) : SSet.{u} :=
  (EnrichedFunctor.obj ((leftFibrationFibre s).app _ (vertex X)) ⟨⟨0⟩⟩).obj

/-- The inclusion of the fibre in the total space. -/
noncomputable def fibreι (X : SSet.LFib S) (s : S _⦋0⦌) : fibre X s ⟶ X.obj.left :=
  (fibreProduct (SSet.const s) X.obj).ι ≫ fst _ _

/-- The fibre is the part of the total space over the vertex. -/
theorem isPullback_fibre (X : SSet.LFib S) (s : S _⦋0⦌) :
    IsPullback (fibreι X s) (stdSimplex.isTerminalObj₀.from _) X.obj.hom (SSet.const s) := by
  have h := isPullback_pullbackOver (SSet.const s : Δ[0] ⟶ S) X.obj
  rwa [stdSimplex.isTerminalObj₀.hom_ext (pullbackOver (SSet.const s) X.obj).hom
    (stdSimplex.isTerminalObj₀.from _)] at h

/-- The arrows out of an object `x` of an ∞-category `C`, as a left fibration over `C`. -/
noncomputable def arrowsFrom {C : SSet.{u}} [Quasicategory C] (x : C _⦋0⦌) : SSet.LFib C :=
  ⟨Over.mk (sliceUnderVertexForget x),
    FurtherNotions.SliceUnder.leftFibrations_sliceUnderVertexForget x⟩

/-- The fibre at `y` of the arrows out of `x` is the space of maps from `x` to `y`. -/
theorem nonempty_fibre_arrowsFrom_iso {C : SSet.{u}} [Quasicategory C] (x y : C _⦋0⦌) :
    Nonempty (fibre (arrowsFrom x) y ≅ leftMappingSpace x y) :=
  nonempty_leftFibrationFibre_slice_iso x y

/-- The fibres vary with the vertex: an edge from `s` to `t` carries the fibre at `s` to the fibre
at `t` by a homotopy over the edge. -/
theorem exists_transport (X : SSet.LFib S) {s t : S _⦋0⦌} (e : Edge s t) :
    ∃ (φ : fibre X s ⟶ fibre X t) (H : fibre X s ⊗ Δ[1] ⟶ X.obj.left),
      H ≫ X.obj.hom = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
        SSet.ι₀ ≫ H = fibreι X s ∧ SSet.ι₁ ≫ H = φ ≫ fibreι X t := by
  have hv (i j : Fin 2) (hij : ∀ k, (SimplexCategory.δ j).toOrderHom k = i) :
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ yonedaEquiv.symm e.edge =
        (SSet.const (S.δ j e.edge) : fibre X s ⟶ S) := by
    rw [const_comp]
    refine congrArg _ (congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ S.map g.op e.edge) ?_)
    ext k
    exact congrArg Fin.val (hij k).symm
  obtain ⟨H, hH, h₀⟩ := SSet.leftFibrations.exists_homotopy_lift₀ X.property
    (snd (fibre X s) Δ[1] ≫ yonedaEquiv.symm e.edge) (fibreι X s) (by
      rw [(isPullback_fibre X s).w, comp_const, SSet.ι₀, lift_snd_assoc, hv 0 1 (by decide),
        e.src_eq])
  refine ⟨(isPullback_fibre X t).lift (SSet.ι₁ ≫ H) (stdSimplex.isTerminalObj₀.from _) ?_, H, hH,
    h₀, ((isPullback_fibre X t).lift_fst _ _ _).symm⟩
  rw [Category.assoc, hH, comp_const, SSet.ι₁, lift_snd_assoc, hv 1 0 (by decide), e.tgt_eq]

/-- The fibre functor takes a map of left fibrations to its restriction to the fibres. -/
theorem leftFibrationFibre_edge {X Y : SSet.LFib S} (g : X ⟶ Y) (s : S _⦋0⦌) :
    ((CoherentNerve.underlying ((leftFibrationFibre s).app (op ⦋1⦌) (edge g))).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).hom ≫
      fibreι Y s = fibreι X s ≫ g.hom.left := by
  let F := pullbackEnrichedFunctor (SSet.const s : Δ[0] ⟶ S)
  have key : (CoherentNerve.underlying ((leftFibrationFibre s).app (op ⦋1⦌) (edge g))).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      (CoherentNerve.underlying pointEnrichedFunctor).map ((CoherentNerve.underlying F).map g) := by
    change (CoherentNerve.underlying (EnrichedFunctor.comp SSet (EnrichedFunctor.comp SSet
      (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ g)) F)
        pointEnrichedFunctor)).map _ = _
    rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_comp_map,
      CoherentNerve.underlying_ofOrderFunctor_map_edgePath]
    rfl
  rw [key, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
  ext n p
  rfl

/-- A left fibration is a trivial fibration exactly when its fibres are contractible. -/
theorem trivialFibrations_iff_fibres (X : SSet.LFib S) :
    trivialFibrations X.obj.hom ↔ ∀ s, trivialFibrations (toUnit (fibre X s)) :=
  trivialFibrations_iff_leftFibrationFibre (vertex X)

end LeftFibrationTests

end InfinityFoundations
