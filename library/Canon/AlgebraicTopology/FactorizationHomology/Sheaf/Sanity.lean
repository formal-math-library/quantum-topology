import Canon.AlgebraicTopology.FactorizationHomology.Sheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HomotopicalAlgebra
  TopologicalSpace Limits Simplicial

namespace TopCat

variable (X : TopCat.{u})

open SSet.modelCategoryQuillen in
/-- The identity `Sing X → Sing X`, a Kan fibration (the terminal object of `A_X^o`). -/
noncomputable def idFibration : (kanFibrationsOver X).FullSubcategory :=
  ⟨Over.mk (𝟙 (toSSet.obj X)), by
    unfold kanFibrationsOver
    exact (inferInstance : Fibration (𝟙 (toSSet.obj X)))⟩

/-- The identity fibration is sent to the point presheaf: every simplicial set
`Fun_{Sing X}(Sing U, Sing X)` has exactly one simplex in each degree. -/
theorem kanFibrationSections_idFibration (U : Opens X) (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((((kanFibrationSections X).obj (idFibration X)).obj (op U)).obj n)) :=
  ⟨{ default := Over.mkIdTerminal.from _
     uniq := fun _ => Over.mkIdTerminal.hom_ext _ _ }⟩

/-- The singular simplicial set of the empty open set has no simplices. -/
lemma singBot_isEmpty (m : SimplexCategoryᵒᵖ) (x : ((singOver X).obj ⊥).left.obj m) : False := by
  obtain ⟨c⟩ : Nonempty C(stdSimplex ℝ (Fin (m.unop.len + 1)), (Opens.toTopCat X).obj ⊥) :=
    ⟨toSSetObjEquiv _ m x⟩
  simpa using (c (Classical.arbitrary _)).2

/-- On the empty open set, `Ψ_X(Y)(∅) = Fun_{Sing X}(∅, Y)` is a point in every degree. -/
theorem kanFibrationSections_bot (Y : (kanFibrationsOver X).FullSubcategory)
    (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((((kanFibrationSections X).obj Y).obj (op ⊥)).obj n)) := by
  let T := (SSet.overTensor (SSet.stdSimplex.obj n.unop)).obj ((singOver X).obj ⊥)
  have hT : ∀ m (x : T.left.obj m), False := fun m x => singBot_isEmpty X m x.2
  let f : T.left ⟶ Y.obj.left :=
    { app m := TypeCat.ofHom fun x => (hT m x).elim
      naturality _ _ _ := by ext x; exact (hT _ x).elim }
  have hf : ∀ g : T.left ⟶ Y.obj.left, g = f := fun g =>
    SSet.hom_ext fun m => by ext x; exact (hT m x).elim
  exact ⟨{ default := Over.homMk f (SSet.hom_ext fun m => by ext x; exact (hT m x).elim)
           uniq := fun g => Over.OverMorphism.ext ((hf g.left).trans (hf _).symm) }⟩

end TopCat

namespace SSet

/-- The point `Δ⁰ → Δ⁰` of the slice over `Δ⁰`. -/
noncomputable abbrev overPoint : Over (Δ[0] : SSet.{0}) := Over.mk (𝟙 Δ[0])

/-- The interval `Δ¹ × Δ⁰ → Δ⁰` of the slice over `Δ⁰`. -/
noncomputable abbrev overInterval : Over (Δ[0] : SSet.{0}) := Over.mk (snd Δ[1] Δ[0])

/-- The relative mapping space `Fun_{Δ⁰}(Δ⁰, Δ¹)` has an edge whose two endpoints differ: the
relative mapping space is not the discrete simplicial set on its vertices. -/
theorem overHom_exists_edge_faces_ne :
    ∃ φ : ((overHom.obj (op overPoint)).obj overInterval).obj (op ⦋1⦌),
      ((overHom.obj (op overPoint)).obj overInterval).map (SimplexCategory.δ 0).op φ ≠
        ((overHom.obj (op overPoint)).obj overInterval).map (SimplexCategory.δ 1).op φ := by
  refine ⟨Over.homMk (𝟙 (Δ[1] ⊗ Δ[0]))
    (by
      show 𝟙 (Δ[1] ⊗ Δ[0]) ≫ snd Δ[1] Δ[0] = snd Δ[1] Δ[0] ≫ 𝟙 Δ[0]
      rw [Category.id_comp, Category.comp_id]), fun h => ?_⟩
  have h' := congrArg (fun g : _ ⟶ overInterval => lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ g.left ≫ fst _ _) h
  simp [overHom, overTensorFunctor, overTensorMap] at h'
  have hδ := stdSimplex.map_injective h'
  have := congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => g.toOrderHom 0) hδ
  simp [SimplexCategory.δ] at this

end SSet

namespace CategoryTheory

/-- Corepresentable functors are closed sheaves whenever every closed cover is a pullback
square. -/
theorem coyoneda_isClosedSheaf {D : Type*} [Category D] (J : ObjectProperty (Square D))
    (hJ : ∀ sq, J sq → sq.IsPullback) (d : Dᵒᵖ) : (coyoneda.obj d).IsClosedSheaf J :=
  fun sq h => sq.isPullback_iff_map_coyoneda_isPullback.1 (hJ sq h) d

/-- With no closed covers, every functor is a closed sheaf. -/
theorem isClosedSheaf_bot {D C : Type*} [Category D] [Category C] (F : D ⥤ C) :
    F.IsClosedSheaf ⊥ :=
  fun _ h => h.elim

/-- The nonemptiness functor `X ↦ [X ≠ ∅]` on types. -/
def nonemptyFunctor : Type ⥤ Type where
  obj X := PLift (Nonempty X)
  map f := TypeCat.ofHom fun h => ⟨h.down.map f⟩

/-- The disjoint-union square `∅ → pt, ∅ → pt, pt ⇉ Bool` (the two points), a pullback. -/
def disjointSquare : Square Type where
  X₁ := PEmpty
  X₂ := PUnit
  X₃ := PUnit
  X₄ := Bool
  f₁₂ := TypeCat.ofHom fun x => x.elim
  f₁₃ := TypeCat.ofHom fun x => x.elim
  f₂₄ := TypeCat.ofHom fun _ => true
  f₃₄ := TypeCat.ofHom fun _ => false
  fac := by ext x; exact x.elim

/-- The nonemptiness functor is not a closed sheaf when the disjoint-union square is a closed
cover: it sends that pullback square to `∅ → pt, ∅ → pt, pt ⇉ pt`, which is not a pullback. -/
theorem nonemptyFunctor_not_isClosedSheaf :
    ¬ nonemptyFunctor.IsClosedSheaf (fun sq => sq = disjointSquare) := by
  intro h
  obtain ⟨x, -, -⟩ := Types.exists_of_isPullback (h (sq := disjointSquare) rfl)
    (⟨⟨PUnit.unit⟩⟩ : PLift (Nonempty PUnit)) (⟨⟨PUnit.unit⟩⟩ : PLift (Nonempty PUnit)) rfl
  exact x.down.elim fun e => e.elim

end CategoryTheory

namespace CategoryTheory

/-- The category `cShv` of closed sheaves of types on `Type` for the disjoint-union cover has two
distinct objects, the corepresentables `Hom(PUnit, -)` (empty at `PEmpty`) and `Hom(PEmpty, -)`
(a point at `PEmpty`), so it is neither the empty nor the one-point category; and no object of it
has underlying functor `nonemptyFunctor`, so it is not all of `Type ⥤ Type`.
Catalogue: qt-def-closed-sheaf. -/
theorem closedSheaf_disjointSquare_test :
    (∃ F G : ClosedSheaf Type (fun sq => sq = disjointSquare) Type,
      F.obj = coyoneda.obj (op PUnit) ∧ G.obj = coyoneda.obj (op PEmpty) ∧ F ≠ G) ∧
    ∀ F : ClosedSheaf Type (fun sq => sq = disjointSquare) Type, F.obj ≠ nonemptyFunctor := by
  have hJ : ∀ sq : Square Type, sq = disjointSquare → sq.IsPullback := by
    rintro _ rfl
    refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x _ _ => x.elim, fun _ _ h => ?_⟩
    · ext x; exact x.elim
    · simp [disjointSquare] at h
  refine ⟨⟨⟨_, coyoneda_isClosedSheaf _ hJ (op PUnit)⟩,
    ⟨_, coyoneda_isClosedSheaf _ hJ (op PEmpty)⟩, rfl, rfl, fun h => ?_⟩,
    fun F hF => nonemptyFunctor_not_isClosedSheaf (hF ▸ F.property)⟩
  have h' := congrArg (fun H : ClosedSheaf Type (fun sq => sq = disjointSquare) Type =>
    Nonempty (H.obj.obj PEmpty)) h
  obtain ⟨f⟩ : Nonempty (PUnit.{1} ⟶ PEmpty.{1}) :=
    cast h'.symm (⟨𝟙 _⟩ : Nonempty (PEmpty.{1} ⟶ PEmpty.{1}))
  exact (f PUnit.unit).elim

end CategoryTheory

namespace FactorizationHomologySheafSanity

open TopCat SSet.modelCategoryQuillen

/-- The singular simplex `Sing f (σ)` is the composite of `σ` with `f`. -/
lemma toSSetObjEquiv_map_app {X Y : TopCat} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) (p : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    Y.toSSetObjEquiv n ((toSSet.map f).app n σ) p = f (X.toSSetObjEquiv n σ p) := rfl

/-- `Sing U → Sing X` is a monomorphism of simplicial sets. -/
lemma mono_toSSet_map_inclusion' (X : TopCat) (U : Opens X) :
    Mono (toSSet.map (Opens.inclusion' U)) := by
  have : Mono (Opens.inclusion' U) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  infer_instance

/-- The square of open sets of the real line for the cover of the line by the
overlapping half lines `(-∞, 1)` and `(0, ∞)`: restriction from the union to the two half lines
and from these to their intersection. -/
def overlapSquare : Square (Opens (TopCat.of ℝ))ᵒᵖ where
  X₁ := op ((⟨Set.Iio 1, isOpen_Iio⟩ : Opens (TopCat.of ℝ)) ⊔ ⟨Set.Ioi 0, isOpen_Ioi⟩)
  X₂ := op ⟨Set.Iio 1, isOpen_Iio⟩
  X₃ := op ⟨Set.Ioi 0, isOpen_Ioi⟩
  X₄ := op ((⟨Set.Iio 1, isOpen_Iio⟩ : Opens (TopCat.of ℝ)) ⊓ ⟨Set.Ioi 0, isOpen_Ioi⟩)
  f₁₂ := (homOfLE le_sup_left).op
  f₁₃ := (homOfLE le_sup_right).op
  f₂₄ := (homOfLE inf_le_left).op
  f₃₄ := (homOfLE inf_le_right).op
  fac := Subsingleton.elim _ _

/-- The simplicial set whose `n`-simplices are the `Bool`-valued functions on the set of
edges of `Δ[n]`; a map `B ⟶ edgeFunctions` is the same as a function on the edges of `B`. -/
def edgeFunctions : SSet.{0} where
  obj n := (⦋1⦌ ⟶ n.unop) → Bool
  map θ := TypeCat.ofHom fun φ e => φ (e ≫ θ.unop)
  map_id n := by
    ext φ e
    simp
  map_comp f g := by
    ext φ e
    simp

/-- The map to `edgeFunctions` given by a function on the edges. -/
def edgeFunctions.homMk {B : SSet.{0}} (f : B.obj (op ⦋1⦌) → Bool) : B ⟶ edgeFunctions where
  app n := TypeCat.ofHom fun b e => f (B.map e.op b)
  naturality n m θ := by
    ext b
    funext e
    simp [edgeFunctions]

/-- The value of `edgeFunctions.homMk f` on an edge, read off at the identity. -/
lemma edgeFunctions.homMk_app_id {B : SSet.{0}} (f : B.obj (op ⦋1⦌) → Bool)
    (b : B.obj (op ⦋1⦌)) : (edgeFunctions.homMk f).app (op ⦋1⦌) b (𝟙 ⦋1⦌) = f b := by
  change f (B.map (𝟙 ⦋1⦌).op b) = f b
  simp

/-- Precomposition of `edgeFunctions.homMk`. -/
lemma edgeFunctions.comp_homMk {A B : SSet.{0}} (j : A ⟶ B) (f : B.obj (op ⦋1⦌) → Bool) :
    j ≫ edgeFunctions.homMk f = edgeFunctions.homMk (fun a => f (j.app (op ⦋1⦌) a)) := by
  ext n a
  funext e
  change f (B.map e.op (j.app n a)) = f (j.app (op ⦋1⦌) (A.map e.op a))
  rw [NatTrans.naturality_apply]

/-- Every map to `edgeFunctions` is of the form `edgeFunctions.homMk`. -/
lemma edgeFunctions.homMk_eta {B : SSet.{0}} (κ : B ⟶ edgeFunctions) :
    edgeFunctions.homMk (fun b => κ.app (op ⦋1⦌) b (𝟙 ⦋1⦌)) = κ := by
  ext n b
  funext e
  change κ.app (op ⦋1⦌) (B.map e.op b) (𝟙 ⦋1⦌) = κ.app n b e
  rw [NatTrans.naturality_apply]
  change κ.app n b (𝟙 ⦋1⦌ ≫ e) = κ.app n b e
  rw [Category.id_comp]

/-- The projection `edgeFunctions × B → B` is a Kan fibration; it even lifts against every
monomorphism, since a function on the edges of a simplicial subset extends to all edges. -/
lemma fibration_snd_edgeFunctions (B : SSet.{0}) : Fibration (snd edgeFunctions B) := by
  rw [fibration_iff]
  intro A' B' ι hι
  have hmono : Mono ι := J_le_monomorphisms _ hι
  have hinj : Function.Injective (ι.app (op ⦋1⦌)) :=
    (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app ι).1 hmono _)
  refine ⟨fun {t b} sq => ⟨⟨{
    l := lift (edgeFunctions.homMk (Function.extend (ι.app (op ⦋1⦌))
      (fun a => (t ≫ fst _ _).app (op ⦋1⦌) a (𝟙 ⦋1⦌)) (fun _ => false))) b
    fac_left := ?_
    fac_right := lift_snd _ _ }⟩⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, edgeFunctions.comp_homMk]
    conv_rhs => rw [← edgeFunctions.homMk_eta (t ≫ fst _ _)]
    congr 1
    funext a
    exact hinj.extend_apply _ _ a
  · rw [Category.assoc, lift_snd, sq.w]

/-- The structure map of `(TopCat.singOver X).obj U` is injective in every simplicial degree and
its image consists of the singular simplices of `X` that lie in `U`, so `TopCat.singOver`
sends `U` to `Sing U` seen inside `Sing X` (and not to all of `Sing X`). -/
theorem singOver_obj_hom_app_injective_and_range (X : TopCat) (U : TopologicalSpace.Opens X)
    (n : SimplexCategoryᵒᵖ) :
    Function.Injective (((TopCat.singOver X).obj U).hom.app n) ∧
      Set.range (((TopCat.singOver X).obj U).hom.app n) =
        {σ | ∀ p, TopCat.toSSetObjEquiv X n σ p ∈ U} := by
  change Function.Injective ((toSSet.map (Opens.inclusion' U)).app n) ∧
      Set.range ((toSSet.map (Opens.inclusion' U)).app n) = _
  have hval : ∀ x : (Opens.toTopCat X).obj U, Opens.inclusion' U x ∈ U := fun x => x.2
  have hinj : Function.Injective (Opens.inclusion' U) := Subtype.val_injective
  refine ⟨fun σ τ h => ?_, Set.ext fun σ => ⟨?_, fun hσ => ?_⟩⟩
  · apply (toSSetObjEquiv ((Opens.toTopCat X).obj U) n).injective
    ext p
    apply hinj
    rw [← toSSetObjEquiv_map_app, ← toSSetObjEquiv_map_app, h]
  · rintro ⟨τ, rfl⟩ p
    rw [toSSetObjEquiv_map_app]
    exact hval _
  · let c : C(stdSimplex ℝ (Fin (n.unop.len + 1)), (Opens.toTopCat X).obj U) :=
      ⟨fun p => (⟨X.toSSetObjEquiv n σ p, hσ p⟩ : U), by fun_prop⟩
    refine ⟨(toSSetObjEquiv ((Opens.toTopCat X).obj U) n).symm c, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    ext p
    rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
    rfl

/-- Closed case of `singOver_obj_hom_app_injective_and_range` on the real line, at the open half
line `(0, ∞)` in degree `1`: the straight path from `1` to `2` lies in the image of the structure
map and the straight path from `1` to `-1` does not. -/
theorem singOver_Ioi_range_straight_paths :
    (toSSetObjEquiv (TopCat.of ℝ) (op ⦋1⦌)).symm
        (⟨fun s => (1 + s 1 : ℝ), continuous_const.add
          ((continuous_apply 1).comp continuous_subtype_val)⟩ :
          C(stdSimplex ℝ (Fin 2), TopCat.of ℝ)) ∈
      Set.range
        (((TopCat.singOver (TopCat.of ℝ)).obj ⟨Set.Ioi 0, isOpen_Ioi⟩).hom.app (op ⦋1⦌)) ∧
    (toSSetObjEquiv (TopCat.of ℝ) (op ⦋1⦌)).symm
        (⟨fun s => (1 - 2 * s 1 : ℝ), continuous_const.sub
          (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩ :
          C(stdSimplex ℝ (Fin 2), TopCat.of ℝ)) ∉
      Set.range
        (((TopCat.singOver (TopCat.of ℝ)).obj ⟨Set.Ioi 0, isOpen_Ioi⟩).hom.app (op ⦋1⦌)) := by
  rw [(singOver_obj_hom_app_injective_and_range (TopCat.of ℝ) ⟨Set.Ioi 0, isOpen_Ioi⟩
    (op ⦋1⦌)).2]
  refine ⟨fun p => ?_, fun h => ?_⟩
  · rw [Equiv.apply_symm_apply]
    have h0 : (0 : ℝ) ≤ (p : Fin 2 → ℝ) 1 := p.2.1 1
    change (0 : ℝ) < 1 + (p : Fin 2 → ℝ) 1
    linarith
  · have h1 := h (stdSimplex.vertex (1 : Fin 2))
    rw [Equiv.apply_symm_apply] at h1
    have h2 : (0 : ℝ) < 1 - 2 * (stdSimplex.vertex (1 : Fin 2) : stdSimplex ℝ (Fin 2)) 1 := h1
    norm_num at h2

/-- The singular set of the positive half-line satisfies `TopCat.kanFibrationsOver` over the
punctured line, where the half-line is a path component, but not over the whole line, where the
path from `1` to `-1` has no lift: a member of the property beside a near miss. The two arguments
are carried at the named objects: horn filling at the half line of the punctured line, and the
lift of the one path from `1` to `-1` along the horn inclusion `Λ[1, 0] ⟶ Δ[1]`. -/
theorem kanFibrationsOver_singOver_halfLine :
    TopCat.kanFibrationsOver (TopCat.of {x : ℝ // x ≠ 0})
        ((TopCat.singOver (TopCat.of {x : ℝ // x ≠ 0})).obj
          ⟨{x | 0 < x.1}, isOpen_lt continuous_const continuous_subtype_val⟩) ∧
      ¬ TopCat.kanFibrationsOver (TopCat.of ℝ)
        ((TopCat.singOver (TopCat.of ℝ)).obj ⟨Set.Ioi 0, isOpen_Ioi⟩) := by
  constructor
  · let X : TopCat.{0} := TopCat.of {x : ℝ // x ≠ 0}
    let U : Opens X := ⟨{x | 0 < x.1}, isOpen_lt continuous_const continuous_subtype_val⟩
    have obj_map : ∀ {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) (σ : (toSSet.obj X).obj n)
        (p : stdSimplex ℝ (Fin (m.unop.len + 1))),
        X.toSSetObjEquiv m ((toSSet.obj X).map g σ) p =
          X.toSSetObjEquiv n σ (stdSimplex.map g.unop p) := fun _ _ _ => rfl
    have hU : ∀ x y : X, Joined x y → x ∈ U → y ∈ U := fun x y hxy hx => by
      by_contra hy
      have hy' : y.1 ≤ 0 := not_lt.1 hy
      obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0
        (continuous_subtype_val.comp hxy.somePath.continuous)
        (by simpa using ⟨hy', le_of_lt hx⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact (hxy.somePath t).2 ht
    have key : ∀ (n : ℕ) (i : Fin (n + 2)),
        HasLiftingProperty (Λ[n + 1, i].ι : (Λ[n + 1, i] : SSet) ⟶ Δ[n + 1])
          (toSSet.map (Opens.inclusion' U)) := by
      intro n i
      have hmono := mono_toSSet_map_inclusion' X U
      refine ⟨fun {t b} sq => ?_⟩
      obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := exists_ne i
      let c : C(stdSimplex ℝ (Fin (n + 1 + 1)), X) :=
        X.toSSetObjEquiv (op ⦋n + 1⦌) (SSet.yonedaEquiv b)
      let q₀ : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex 0
      have hq₀ : c (stdSimplex.map (SimplexCategory.δ j) q₀) ∈ U := by
        have h1 : SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ b) =
            (toSSet.obj X).map (SimplexCategory.δ j).op (SSet.yonedaEquiv b) :=
          (SSet.yonedaEquiv_naturality _ _).symm
        have h2 : (SSet.horn.ι i j hj ≫ t) ≫ toSSet.map (Opens.inclusion' U) =
            SSet.stdSimplex.δ j ≫ b := by
          rw [Category.assoc, sq.w, ← Category.assoc, SSet.horn.ι_ι]
        have h3 := congrArg (fun ψ => X.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv ψ) q₀) h2
        simp only [h1, SSet.yonedaEquiv_comp] at h3
        rw [obj_map, toSSetObjEquiv_map_app] at h3
        have h4 : c (stdSimplex.map (SimplexCategory.δ j) q₀) = Opens.inclusion' U _ := h3.symm
        rw [h4]
        exact Subtype.property _
      have hc : ∀ q, c q ∈ U := fun q =>
        hU _ _ ((PathConnectedSpace.joined (stdSimplex.map (SimplexCategory.δ j) q₀) q).map
          c.continuous) hq₀
      let c' : C(stdSimplex ℝ (Fin (n + 1 + 1)), (Opens.toTopCat X).obj U) :=
        ⟨fun q => (⟨c q, hc q⟩ : U), by fun_prop⟩
      let l : Δ[n + 1] ⟶ toSSet.obj ((Opens.toTopCat X).obj U) :=
        SSet.yonedaEquiv.symm ((toSSetObjEquiv _ (op ⦋n + 1⦌)).symm c')
      have hl : l ≫ toSSet.map (Opens.inclusion' U) = b := by
        apply SSet.yonedaEquiv.injective
        apply (X.toSSetObjEquiv (op ⦋n + 1⦌)).injective
        ext q
        rw [SSet.yonedaEquiv_comp, toSSetObjEquiv_map_app]
        simp only [l, Equiv.apply_symm_apply]
        rfl
      exact ⟨⟨{ l := l
                fac_left := by
                  rw [← cancel_mono (toSSet.map (Opens.inclusion' U)), Category.assoc, hl, sq.w]
                fac_right := hl }⟩⟩
    change Fibration (toSSet.map (Opens.inclusion' U))
    rw [fibration_iff]
    intro A B ι hι
    simp only [J, MorphismProperty.iSup_iff] at hι
    obtain ⟨n, ⟨i⟩⟩ := hι
    exact key n i
  · intro h
    let X : TopCat.{0} := TopCat.of ℝ
    let U : Opens X := ⟨Set.Ioi 0, isOpen_Ioi⟩
    have obj_map : ∀ {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) (σ : (toSSet.obj X).obj n)
        (p : stdSimplex ℝ (Fin (m.unop.len + 1))),
        X.toSSetObjEquiv m ((toSSet.obj X).map g σ) p =
          X.toSSetObjEquiv n σ (stdSimplex.map g.unop p) := fun _ _ _ => rfl
    have hfib : Fibration (toSSet.map (Opens.inclusion' U)) := h
    let x : X := (1 : ℝ)
    let y : X := (-1 : ℝ)
    let γ : Path x y := (PathConnectedSpace.joined (1 : ℝ) (-1)).somePath
    have hx : x ∈ U := show (0 : ℝ) < 1 from zero_lt_one
    have h1 : y ∈ U := by
      let c : C(stdSimplex ℝ (Fin 2), X) := ⟨fun s => γ.extend (s 1),
        γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)⟩
      let b : Δ[1] ⟶ toSSet.obj X := SSet.yonedaEquiv.symm ((X.toSSetObjEquiv (op ⦋1⦌)).symm c)
      let c₀ : C(stdSimplex ℝ (Fin 1), (Opens.toTopCat X).obj U) :=
        ContinuousMap.const _ (⟨x, hx⟩ : U)
      let x₀ : Δ[0] ⟶ toSSet.obj ((Opens.toTopCat X).obj U) :=
        SSet.yonedaEquiv.symm ((toSSetObjEquiv _ (op ⦋0⦌)).symm c₀)
      have comm : ∀ (j : Fin 2) (hj : j ≠ 0),
          (fun _ _ => x₀ : ∀ (j : Fin 2) (_ : j ≠ 0), Δ[0] ⟶ _) j hj ≫
            toSSet.map (Opens.inclusion' U) = SSet.stdSimplex.δ j ≫ b := by
        intro j hj
        obtain rfl : j = 1 := by omega
        apply SSet.yonedaEquiv.injective
        apply (X.toSSetObjEquiv (op ⦋0⦌)).injective
        ext p
        have h1 : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ b) =
            (toSSet.obj X).map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv b) :=
          (SSet.yonedaEquiv_naturality _ _).symm
        rw [h1, obj_map, SSet.yonedaEquiv_comp, toSSetObjEquiv_map_app]
        simp only [x₀, b, Equiv.apply_symm_apply]
        obtain rfl : p = (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1)) :=
          Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
        change x = γ.extend
          ((stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) (stdSimplex.vertex (0 : Fin 1))) 1)
        rw [stdSimplex.map_vertex]
        have h0 : (SimplexCategory.δ (1 : Fin 2)) (0 : Fin 1) = 0 := rfl
        simp [h0]
      obtain ⟨φ, -, hφ⟩ := SSet.horn.IsCompatible.exists_lift (i := (0 : Fin 2))
        (f := fun _ _ => x₀) trivial (toSSet.map (Opens.inclusion' U)) b comm
      have h2 := congrArg
        (fun ψ => X.toSSetObjEquiv (op ⦋1⦌) (SSet.yonedaEquiv ψ) (stdSimplex.vertex 1)) hφ
      simp only [SSet.yonedaEquiv_comp, toSSetObjEquiv_map_app, b, Equiv.apply_symm_apply] at h2
      have h3 : c (stdSimplex.vertex 1) = y := by
        change γ.extend ((stdSimplex.vertex (1 : Fin 2) : stdSimplex ℝ (Fin 2)) 1) = y
        simp
      rw [← h3, ← h2]
      exact (toSSetObjEquiv _ (op ⦋1⦌) (SSet.yonedaEquiv φ) (stdSimplex.vertex 1)).2
    have h1' : (0 : ℝ) < -1 := h1
    linarith

/-- For an open `U` whose singular set is a Kan fibration over `Sing X` (a union of path
components), `TopCat.kanFibrationSections` sends it to the presheaf represented by `U`: in every
simplicial degree the sections over an open `V` form a singleton when `V ≤ U` and the empty set
otherwise. The hypothesis `hU` is met by the positive half line of the punctured line (the first
part of `kanFibrationsOver_singOver_halfLine`); no other row of this file exhibits an open set
that meets it, and no row evaluates this statement at a named open set. -/
theorem kanFibrationSections_singOver_representable (X : TopCat)
    (U V : TopologicalSpace.Opens X)
    (hU : TopCat.kanFibrationsOver X ((TopCat.singOver X).obj U)) (n : SimplexCategoryᵒᵖ) :
    (Nonempty ((((TopCat.kanFibrationSections X).obj ⟨(TopCat.singOver X).obj U, hU⟩).obj
        (Opposite.op V)).obj n) ↔ V ≤ U) ∧
      Subsingleton ((((TopCat.kanFibrationSections X).obj ⟨(TopCat.singOver X).obj U, hU⟩).obj
        (Opposite.op V)).obj n) := by
  have hmono := mono_toSSet_map_inclusion' X U
  let T : Over (toSSet.obj X) :=
    (SSet.overTensor (SSet.stdSimplex.obj n.unop)).obj ((singOver X).obj V)
  change (Nonempty (T ⟶ (singOver X).obj U) ↔ V ≤ U) ∧
    Subsingleton (T ⟶ (singOver X).obj U)
  refine ⟨⟨fun ⟨φ⟩ x hx => ?_, fun h => ⟨?_⟩⟩, ⟨fun φ ψ => ?_⟩⟩
  ·
    let cx : C(stdSimplex ℝ (Fin (n.unop.len + 1)), (Opens.toTopCat X).obj V) :=
      ContinuousMap.const _ (⟨x, hx⟩ : V)
    let s : T.left.obj n :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop), (toSSetObjEquiv _ n).symm cx)
    let q : stdSimplex ℝ (Fin (n.unop.len + 1)) := stdSimplex.vertex 0
    let φl : T.left ⟶ toSSet.obj ((Opens.toTopCat X).obj U) := φ.left
    have hw : φl ≫ toSSet.map (Opens.inclusion' U) = T.hom := Over.w φ
    have h1 : X.toSSetObjEquiv n ((T.hom).app n s) q = x := by
      change X.toSSetObjEquiv n ((toSSet.map (Opens.inclusion' V)).app n
        ((toSSetObjEquiv _ n).symm cx)) q = x
      rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
      rfl
    have h2 : x = Opens.inclusion' U (toSSetObjEquiv _ n (φl.app n s) q) := by
      rw [← h1, ← hw]
      rfl
    rw [h2]
    exact Subtype.property _
  · exact (Over.homMk (snd _ _) rfl : T ⟶ (singOver X).obj V) ≫ (singOver X).map (homOfLE h)
  · exact Over.OverMorphism.ext
      ((cancel_mono (toSSet.map (Opens.inclusion' U))).1 ((Over.w φ).trans (Over.w ψ).symm))

/-- `Functor.IsClosedSheaf` asks that a square be carried to a strict pullback of simplicial sets:
the 1-categorical shadow that the module header declares (for the ∞-category of spaces a limit
diagram means a homotopy pullback, which a 1-category does not record). This example shows that
declared narrowing at a named square: over the real line there is a Kan fibration `Y → Sing ℝ`
(the projection `edgeFunctions × Sing ℝ → Sing ℝ`) whose presheaf of sections is not a closed
sheaf in the strict sense for the cover of `ℝ` by the overlapping half-lines `(-∞, 1)` and
`(0, ∞)`, since two sections over `ℝ` can agree over both half-lines and differ on the path from
`-1` to `2`. It contradicts no statement of this library: none says that the sections presheaf
is a closed sheaf in the strict sense. -/
theorem kanFibrationSections_not_isClosedSheaf_overlap :
    ∃ Y : (TopCat.kanFibrationsOver (TopCat.of ℝ)).FullSubcategory,
      ¬ CategoryTheory.Functor.IsClosedSheaf
        (fun sq => sq = overlapSquare)
        ((TopCat.kanFibrationSections (TopCat.of ℝ)).obj Y) := by
  classical
  let X : TopCat.{0} := TopCat.of ℝ
  let U : Opens X := ⟨Set.Iio 1, isOpen_Iio⟩
  let V : Opens X := ⟨Set.Ioi 0, isOpen_Ioi⟩
  let Y : (kanFibrationsOver X).FullSubcategory :=
    ⟨Over.mk (snd edgeFunctions (toSSet.obj X)), fibration_snd_edgeFunctions _⟩
  refine ⟨Y, fun h => ?_⟩
  have hp : IsPullback _ _ _ _ := h (sq := overlapSquare) rfl
  have hp0 := hp.app (op ⦋0⦌)
  let T (W : Opens X) : Over (toSSet.obj X) :=
    (SSet.overTensor (SSet.stdSimplex.obj ⦋0⦌)).obj ((singOver X).obj W)
  let r {W W' : Opens X} (i : W ⟶ W') : T W ⟶ T W' :=
    (SSet.overTensor (SSet.stdSimplex.obj ⦋0⦌)).map ((singOver X).map i)
  let pt (ρ : (toSSet.obj ((Opens.toTopCat X).obj (U ⊔ V))).obj (op ⦋1⦌))
      (p : stdSimplex ℝ (Fin 2)) : X :=
    Opens.inclusion' (U ⊔ V) (toSSetObjEquiv _ (op ⦋1⦌) ρ p)
  let g' : (T (U ⊔ V)).left.obj (op ⦋1⦌) → Bool := fun x =>
    decide (¬ ((∀ p, pt x.2 p ∈ U) ∨ (∀ p, pt x.2 p ∈ V)))
  let φ (k : (T (U ⊔ V)).left.obj (op ⦋1⦌) → Bool) : T (U ⊔ V) ⟶ Y.obj :=
    Over.homMk (lift (edgeFunctions.homMk k) (T (U ⊔ V)).hom) (lift_snd _ _)
  have hres : ∀ {W : Opens X} (i : W ⟶ U ⊔ V),
      (∀ a : (T W).left.obj (op ⦋1⦌), g' ((r i).left.app (op ⦋1⦌) a) = false) →
        r i ≫ φ (fun _ => false) = r i ≫ φ g' := by
    intro W i hi
    apply Over.OverMorphism.ext
    change (r i).left ≫ lift (edgeFunctions.homMk fun _ => false) (T (U ⊔ V)).hom =
      (r i).left ≫ lift (edgeFunctions.homMk g') (T (U ⊔ V)).hom
    rw [comp_lift, comp_lift, edgeFunctions.comp_homMk, edgeFunctions.comp_homMk]
    congr 2
    funext a
    exact (hi a).symm
  have hU : r (homOfLE le_sup_left) ≫ φ (fun _ => false) = r (homOfLE le_sup_left) ≫ φ g' :=
    hres _ fun a => decide_eq_false (not_not.2 (Or.inl fun p =>
      (toSSetObjEquiv ((Opens.toTopCat X).obj U) (op ⦋1⦌) a.2 p).2))
  have hV : r (homOfLE le_sup_right) ≫ φ (fun _ => false) = r (homOfLE le_sup_right) ≫ φ g' :=
    hres _ fun a => decide_eq_false (not_not.2 (Or.inr fun p =>
      (toSSetObjEquiv ((Opens.toTopCat X).obj V) (op ⦋1⦌) a.2 p).2))
  have heq : φ (fun _ => false) = φ g' := Types.ext_of_isPullback hp0 hU hV
  have hcov : ∀ x : ℝ, x ∈ U ⊔ V := fun x =>
    (lt_or_ge x 1).imp id fun hx => lt_of_lt_of_le zero_lt_one hx
  let c₀ : C(stdSimplex ℝ (Fin 2), (Opens.toTopCat X).obj (U ⊔ V)) :=
    ⟨fun s => (⟨-1 + 3 * s 1, hcov _⟩ : (U ⊔ V : Opens X)),
      Continuous.subtype_mk (continuous_const.add
        (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))) _⟩
  let x₀ : (T (U ⊔ V)).left.obj (op ⦋1⦌) :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0),
      (toSSetObjEquiv _ (op ⦋1⦌)).symm c₀)
  have hpt : ∀ p : stdSimplex ℝ (Fin 2), pt x₀.2 p = (-1 + 3 * p 1 : ℝ) := fun p => by
    simp only [pt, x₀, Equiv.apply_symm_apply]
    rfl
  have hg : g' x₀ = true := decide_eq_true (by
    rintro (hx | hx)
    · have h2 : (-1 + 3 * (stdSimplex.vertex (1 : Fin 2) : stdSimplex ℝ (Fin 2)) 1 : ℝ) < 1 :=
        hpt _ ▸ hx (stdSimplex.vertex 1)
      norm_num at h2
    · have h2 : (0 : ℝ) < -1 + 3 * (stdSimplex.vertex (0 : Fin 2) : stdSimplex ℝ (Fin 2)) 1 :=
        hpt _ ▸ hx (stdSimplex.vertex 0)
      norm_num at h2)
  have h1 := congrArg
    (fun ψ : T (U ⊔ V) ⟶ Y.obj => (ψ.left ≫ fst _ _).app (op ⦋1⦌) x₀ (𝟙 ⦋1⦌)) heq
  simp only [φ, Over.homMk_left, lift_fst, edgeFunctions.homMk_app_id, hg] at h1
  exact Bool.false_ne_true h1

end FactorizationHomologySheafSanity
