import Canon.AlgebraicTopology.OrthogonalSpace.EquivariantHomotopySet

open CategoryTheory Limits Opposite
open scoped Matrix
open GSpaceCat (fixedPoints)

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "ℒ(" n ", " k ")" => (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩

namespace OrthogonalSpace.EquivariantHomotopySet.Sanity

/-- A finite discrete group is a (zero-dimensional) compact Lie group. -/
theorem isCompactLieGroup_of_finite (K : Type) [Group K] [TopologicalSpace K] [Finite K]
    [DiscreteTopology K] : IsCompactLieGroup K := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) K := ChartedSpace.ofDiscreteTopology
  refine ⟨inferInstance, 0, ‹_›, ?_⟩
  exact
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }

/-- Points of `Bool` joined by a path are equal. -/
theorem eq_of_path_bool {a b : Bool} (p : Path a b) : a = b := by
  simpa using (isPreconnected_range p.continuous).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩

/-- The discrete topology on `S₃`. -/
instance : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
instance : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
/-- The discrete topology on `C₂`. -/
instance : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
instance : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩

/-- The identity matrix commutes with every stage representation of a universe. -/
theorem one_comm {K : Type} [Group K] [TopologicalSpace K] {𝕌 : Type*} [NormedAddCommGroup 𝕌]
    [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse K 𝕌} (U : CompleteUniverse 𝒰) (m : ℕ)
    (g : K) :
    (U.rep m g).1 * (1 : Matrix (Fin (U.dim m)) (Fin (U.dim m)) ℝ) = 1 * (U.rep m g).1 := by
  rw [Matrix.mul_one, Matrix.one_mul]

/-- The constant orthogonal space `ℝⁿ ↦ T`, all structure maps the identity. -/
def constSpace (T : TopCat.{0}) : OrthogonalSpace.{0} :=
  ⟨(Functor.const _).obj T, fun _ _ => continuous_snd⟩

/-- The one-point `K`-space. -/
def point (K : Type) [Group K] [TopologicalSpace K] : GSpaceCat.{0} K :=
  ⟨{ V := TopCat.of PUnit, ρ := 1 }, continuous_snd⟩

/-- `C₂` as a compact Lie group. -/
abbrev c2 : CompactLieGroupCat :=
  { carrier := Multiplicative (ZMod 2), isCompactLieGroup := isCompactLieGroup_of_finite _ }

/-- `S₃` as a compact Lie group: a finite group is a compact Lie group of dimension zero (Schwede,
Definition 1.4.1, p. 64, the global family of all finite groups). -/
abbrev s3 : CompactLieGroupCat :=
  { carrier := Equiv.Perm (Fin 3), isCompactLieGroup := isCompactLieGroup_of_finite _ }

/-- Conjugation `x ↦ g⁻¹ x g` of `S₃`. -/
def inner (g : Equiv.Perm (Fin 3)) : s3 ⟶ s3 :=
  ⟨(MulAut.conj g⁻¹ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)),
    continuous_of_discreteTopology (α := Equiv.Perm (Fin 3))⟩

/-- The trivial homomorphism `C₂ → C₂`. -/
def trivialHom : c2 ⟶ c2 := ⟨1, continuous_const⟩

variable {K : Type} [Group K] [TopologicalSpace K] {𝕌 : Type*} [NormedAddCommGroup 𝕌]
  [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse K 𝕌}
  {G : Type} [Group G] [TopologicalSpace G] {𝕍 : Type*} [NormedAddCommGroup 𝕍]
  [InnerProductSpace ℝ 𝕍] {𝒱 : CoordinateFree.GUniverse G 𝕍}

/-- The point `x` of `T` as a `K`-fixed point of the `m`th stage of `constSpace T`. -/
def fixedPt (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (m : ℕ) (x : T) :
    (fixedPoints Set.univ).obj ((U.stages.obj (constSpace T)).obj m) := ⟨x, fun _ _ => rfl⟩

/-- The constant `K`-map `* → T` at `x`, into the `m`th stage of `constSpace T`. -/
def pointMap (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (m : ℕ) (x : T) :
    point K ⟶ (U.stages.obj (constSpace T)).obj m :=
  ObjectProperty.homMk { hom := TopCat.ofHom (ContinuousMap.const _ x), comm := fun _ => rfl }

/-- The diagram of `π₀^K(constSpace T)`. -/
abbrev piZeroDiagram (U : CompleteUniverse 𝒰) (T : TopCat.{0}) : ℕ ⥤ Type :=
  U.stages.obj (constSpace T) ⋙ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy

/-- The diagram of `[*, constSpace T]^K`. -/
abbrev hcDiagram (U : CompleteUniverse 𝒰) (T : TopCat.{0}) : ℕ ⥤ Type :=
  U.stages.obj (constSpace T) ⋙ (point K).homotopyClasses

/-- The step `m → m + 1` of the stage diagram is the structure map along `ℝ^{d_m} → ℝ^{d_{m+1}}`. -/
theorem stages_map_succ (U : CompleteUniverse 𝒰) (Y : OrthogonalSpace.{0}) (m : ℕ) :
    (U.stages.obj Y).map (homOfLE (Nat.le_add_right m 1)) =
      (structureMap (U.continuous_rep m) (U.continuous_rep (m + 1)) (U.step m)
        (U.step_comm m)).app Y :=
  congrArg (fun φ => NatTrans.app φ Y) (Functor.ofSequence_map_homOfLE_succ _ m)

/-- The colimit of the stage diagram is `Y(U_K)` of `OrthogonalSpace.GlobalModel`. -/
theorem stages_comp_colim [HasColimitsOfShape ℕ (GSpaceCat.{0} K)] (U : CompleteUniverse 𝒰) :
    U.stages ⋙ colim = U.underlying :=
  rfl

/-- `π₀` of the two-point discrete space has two elements. -/
theorem zerothHomotopy_bool_ne :
    (ZerothHomotopy.mk true : TopCat.zerothHomotopy.obj (TopCat.of Bool)) ≠
      ZerothHomotopy.mk false :=
  fun h => (by decide : true ≠ false) (eq_of_path_bool (Quotient.exact h).some)

/-- `π₀` of the constant map `Bool → Bool` at `true` sends `[false]` to `[true]`. -/
theorem zerothHomotopy_map_const :
    TopCat.zerothHomotopy.map (TopCat.ofHom (ContinuousMap.const (TopCat.of Bool) true))
      (ZerothHomotopy.mk false) = ZerothHomotopy.mk true :=
  rfl

/-- The class of a fixed point of `constSpace T` is unchanged by one step of the universe. -/
theorem iota_succ (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (m : ℕ) (x : T) :
    colimit.ι (piZeroDiagram U T) m (ZerothHomotopy.mk (fixedPt U T m x)) =
      colimit.ι (piZeroDiagram U T) (m + 1) (ZerothHomotopy.mk (fixedPt U T (m + 1) x)) :=
  Types.colimit_sound (homOfLE (Nat.le_add_right m 1)) (by
    show TopCat.zerothHomotopy.map ((fixedPoints Set.univ).map
      ((U.stages.obj (constSpace T)).map (homOfLE (Nat.le_add_right m 1))))
        (ZerothHomotopy.mk (fixedPt U T m x)) = _
    rw [stages_map_succ]; rfl)

/-- The class of a fixed point of `constSpace T` does not depend on the stage. -/
theorem iota_const (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (x : T) : ∀ k : ℕ,
    colimit.ι (piZeroDiagram U T) 0 (ZerothHomotopy.mk (fixedPt U T 0 x)) =
      colimit.ι (piZeroDiagram U T) k (ZerothHomotopy.mk (fixedPt U T k x))
  | 0 => rfl
  | k + 1 => (iota_const U T x k).trans (iota_succ U T k x)

/-- Fixed points of `constSpace T` joined by a path in `T` have the same path component. -/
theorem mk_fixedPt_eq (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (m : ℕ) {x x' : T}
    (p : Path x x') : ZerothHomotopy.mk (fixedPt U T m x) = ZerothHomotopy.mk (fixedPt U T m x') :=
  ZerothHomotopy.sound
    { toFun := fun t => fixedPt U T m (p t)
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }

/-- The stagewise class map `π₀(Y(ℝ^{d_m})^K) → π₀(T)` for `Y = constSpace T`. -/
def decodeApp (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (m : ℕ) :
    (piZeroDiagram U T).obj m ⟶ ZerothHomotopy T :=
  TypeCat.ofHom (ZerothHomotopy.lift (fun y => ZerothHomotopy.mk y.1) fun _ _ p =>
    ZerothHomotopy.sound (p.map continuous_subtype_val))

/-- The cocone of the stagewise class maps. -/
def decodeCocone (U : CompleteUniverse 𝒰) (T : TopCat.{0}) : Cocone (piZeroDiagram U T) :=
  ⟨ZerothHomotopy T, NatTrans.ofSequence (decodeApp U T) fun m => by
    rw [Functor.comp_map, Functor.comp_map, stages_map_succ]
    exact ConcreteCategory.hom_ext _ _ fun a => by
      obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a; rfl⟩

/-- The class map `π₀^K(constSpace T) → π₀(T)`, `[y] ↦ [y]`. -/
noncomputable def decode (U : CompleteUniverse 𝒰) (T : TopCat.{0}) :
    PiZero U (constSpace T) ⟶ ZerothHomotopy T :=
  colimit.desc _ (decodeCocone U T)

/-- `decode` sends the class of a fixed point `y` to the path component of `y`. -/
theorem decode_iota (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (m : ℕ)
    (y : (fixedPoints Set.univ).obj ((U.stages.obj (constSpace T)).obj m)) :
    decode U T (colimit.ι (piZeroDiagram U T) m (ZerothHomotopy.mk y)) = ZerothHomotopy.mk y.1 :=
  ConcreteCategory.congr_hom (colimit.ι_desc (decodeCocone U T) m) (ZerothHomotopy.mk y)

/-- `π₀^K(constSpace T) ≅ π₀(T)`: `decode` is a bijection. -/
theorem decode_bijective (U : CompleteUniverse 𝒰) (T : TopCat.{0}) :
    Function.Bijective (decode U T) := by
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · obtain ⟨m, a, rfl⟩ := Types.jointly_surjective' a
    obtain ⟨k, b, rfl⟩ := Types.jointly_surjective' b
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective b
    have h' := (decode_iota U T m y).symm.trans (h.trans (decode_iota U T k z))
    obtain ⟨p⟩ := Quotient.exact h'
    exact (iota_const U T y.1 m).symm.trans
      ((congrArg _ (mk_fixedPt_eq U T 0 p)).trans (iota_const U T z.1 k))
  · obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective z
    exact ⟨_, decode_iota U T 0 (fixedPt U T 0 x)⟩

/-- `π₀^K` of the constant orthogonal space `ℝ` is a single point (π₀, not the points). -/
theorem piZero_real_subsingleton (U : CompleteUniverse 𝒰) :
    Subsingleton (PiZero U (constSpace (TopCat.of ℝ))) :=
  ⟨fun _ _ => (decode_bijective U _).1 (Subsingleton.elim (α := ZerothHomotopy ℝ) _ _)⟩

/-- The classes of `true` and `false` in `π₀^K(constSpace Bool)` differ. -/
theorem piZero_iota_bool_ne (U : CompleteUniverse 𝒰) :
    Limits.colimit.ι (piZeroDiagram U (TopCat.of Bool)) 0 (ZerothHomotopy.mk (fixedPt U _ 0 true)) ≠
      Limits.colimit.ι (piZeroDiagram U (TopCat.of Bool)) 0
        (ZerothHomotopy.mk (fixedPt U _ 0 false)) := fun h =>
  zerothHomotopy_bool_ne ((decode_iota U _ 0 _).symm.trans
    ((congrArg (decode U _) h).trans (decode_iota U _ 0 _)))

/-- The underlying space of a `K`-space. -/
abbrev forgetSpace (K : Type) [Group K] [TopologicalSpace K] : GSpaceCat.{0} K ⥤ TopCat.{0} :=
  ObjectProperty.ι _ ⋙ Action.forget TopCat K

/-- For `K` trivial, the `K`-fixed points of a `K`-space are the whole space. -/
def fixedPointsIsoTrivial [Subsingleton K] : fixedPoints.{0} (Set.univ : Set K) ≅ forgetSpace K :=
  NatIso.ofComponents (fun X => TopCat.isoOfHomeo
    { toFun := Subtype.val
      invFun := fun x => ⟨x, fun g _ => by rw [Subsingleton.elim g 1, map_one]; rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }) fun _ => rfl

/-- For `K` trivial, `π₀^K(Y) ≅ colim_m π₀(Y(ℝ^{d_m}))`: path components of the stages, with no
fixed-point condition (the source's `π₀^e(Y)`). -/
theorem piZero_trivial [Subsingleton K] (U : CompleteUniverse 𝒰) (Y : OrthogonalSpace.{0}) :
    Nonempty (PiZero U Y ≃ colimit (U.stages.obj Y ⋙ forgetSpace K ⋙ TopCat.zerothHomotopy)) :=
  ⟨(HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (U.stages.obj Y)
    (Functor.isoWhiskerRight fixedPointsIsoTrivial TopCat.zerothHomotopy))).toEquiv⟩

/-- The stagewise map `[*, Y(ℝ^{d_m})]^K → π₀(T)`, `[f] ↦ [f(*)]`, for `Y = constSpace T`. -/
def decodeHApp (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (m : ℕ) :
    (hcDiagram U T).obj m ⟶ ZerothHomotopy T :=
  TypeCat.ofHom (Quot.lift (fun f => ZerothHomotopy.mk (f.hom.hom.hom PUnit.unit))
    fun _ _ ⟨H⟩ => ZerothHomotopy.sound
      { toFun := fun t => H (t, PUnit.unit)
        continuous_toFun := (map_continuous H).comp (continuous_id.prodMk continuous_const)
        source' := H.apply_zero _
        target' := H.apply_one _ })

/-- The cocone of the stagewise maps `[f] ↦ [f(*)]`. -/
def decodeHCocone (U : CompleteUniverse 𝒰) (T : TopCat.{0}) : Cocone (hcDiagram (K := K) U T) :=
  ⟨ZerothHomotopy T, NatTrans.ofSequence (decodeHApp U T) fun m => by
    rw [Functor.comp_map, stages_map_succ]
    exact ConcreteCategory.hom_ext _ _ fun a => by
      obtain ⟨f, rfl⟩ := Quot.exists_rep a; rfl⟩

/-- The class map `[*, constSpace T]^K → π₀(T)`, `[f] ↦ [f(*)]`. -/
noncomputable def decodeH (U : CompleteUniverse 𝒰) (T : TopCat.{0}) :
    EquivariantHomotopySet U (point K) (constSpace T) ⟶ ZerothHomotopy T :=
  colimit.desc _ (decodeHCocone U T)

/-- `decodeH` evaluates a representing `K`-map at the point. -/
theorem decodeH_iota (U : CompleteUniverse 𝒰) (T : TopCat.{0}) (m : ℕ)
    (f : point K ⟶ (U.stages.obj (constSpace T)).obj m) :
    decodeH U T (colimit.ι (hcDiagram U T) m (Quot.mk _ f)) =
      ZerothHomotopy.mk (f.hom.hom.hom PUnit.unit) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (decodeHCocone U T) m) (Quot.mk _ f)

/-- The constant maps at `true` and `false` give different classes of `[*, constSpace Bool]^K`. -/
theorem equivariantHomotopySet_bool_ne (U : CompleteUniverse 𝒰) :
    Limits.colimit.ι (hcDiagram U (TopCat.of Bool)) 0 (Quot.mk _ (pointMap U _ 0 true)) ≠
      Limits.colimit.ι (hcDiagram U (TopCat.of Bool)) 0 (Quot.mk _ (pointMap U _ 0 false)) :=
  fun h => zerothHomotopy_bool_ne ((decodeH_iota U _ 0 _).symm.trans
    ((congrArg (decodeH U _) h).trans (decodeH_iota U _ 0 _)))

/-- At a single stage, the constant maps at `true` and `false` are not `K`-homotopic. -/
theorem homotopyClasses_bool_ne (U : CompleteUniverse 𝒰) :
    (Quot.mk _ (pointMap U (TopCat.of Bool) 0 true) :
      (point K).homotopyClasses.obj ((U.stages.obj (constSpace (TopCat.of Bool))).obj 0)) ≠
      Quot.mk _ (pointMap U (TopCat.of Bool) 0 false) :=
  fun h => equivariantHomotopySet_bool_ne U (congrArg (colimit.ι (hcDiagram U _) 0) h)

/-- `[*, constSpace ℝ]^K` is a single point: maps are identified up to homotopy. -/
theorem equivariantHomotopySet_real_subsingleton (U : CompleteUniverse 𝒰) :
    Subsingleton (EquivariantHomotopySet U (point K) (constSpace (TopCat.of ℝ))) := by
  have hstage : ∀ m (a b : (hcDiagram U (TopCat.of ℝ)).obj m), a = b := fun m a b => by
    obtain ⟨f, rfl⟩ := Quot.exists_rep a
    obtain ⟨f', rfl⟩ := Quot.exists_rep b
    let γ := PathConnectedSpace.somePath (X := ℝ) (f.hom.hom.hom PUnit.unit)
      (f'.hom.hom.hom PUnit.unit)
    exact Quot.sound ⟨{ toFun := fun p => γ.toFun p.1
                        continuous_toFun := γ.continuous_toFun.comp continuous_fst
                        map_zero_left := fun x => by cases x; exact γ.source
                        map_one_left := fun x => by cases x; exact γ.target
                        prop' := fun _ _ _ => rfl }⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨m, a, rfl⟩ := Types.jointly_surjective' a
  obtain ⟨k, b, rfl⟩ := Types.jointly_surjective' b
  exact Types.colimit_sound' (homOfLE (le_max_left m k)) (homOfLE (le_max_right m k))
    (hstage _ _ _)

/-- `[*, X]^K ≃ π₀(X^K)`: a `K`-map from the point is a `K`-fixed point, a `K`-homotopy between
two such is a path of fixed points. -/
def pointEquiv (X : GSpaceCat.{0} K) :
    (point K).homotopyClasses.obj X ≃ (fixedPoints Set.univ ⋙ TopCat.zerothHomotopy).obj X where
  toFun := Quot.lift (fun f => ZerothHomotopy.mk ⟨f.hom.hom.hom PUnit.unit, fun g _ =>
      (congrArg (fun k => k.hom PUnit.unit) (f.hom.comm g)).symm⟩)
    fun _ _ ⟨H⟩ => ZerothHomotopy.sound
      { toFun := fun t => ⟨H (t, PUnit.unit), fun g _ => (H.prop t g PUnit.unit).symm⟩
        continuous_toFun :=
          ((map_continuous H).comp (continuous_id.prodMk continuous_const)).subtype_mk _
        source' := Subtype.ext (H.apply_zero _)
        target' := Subtype.ext (H.apply_one _) }
  invFun := ZerothHomotopy.lift (fun x => Quot.mk _ (ObjectProperty.homMk
      { hom := TopCat.ofHom (ContinuousMap.const _ x.1)
        comm := fun g => ConcreteCategory.hom_ext _ _ fun _ => (x.2 g trivial).symm }))
    fun _ _ p => Quot.sound ⟨{ toFun := fun q => (p q.1).1
                               continuous_toFun :=
                                 continuous_subtype_val.comp (p.continuous.comp continuous_fst)
                               map_zero_left := fun _ => congrArg Subtype.val p.source
                               map_one_left := fun _ => congrArg Subtype.val p.target
                               prop' := fun t g _ => ((p t).2 g trivial).symm }⟩
  left_inv a := by
    obtain ⟨f, rfl⟩ := Quot.exists_rep a
    exact congrArg (Quot.mk _) (ObjectProperty.hom_ext _ (Action.Hom.ext
      (ConcreteCategory.hom_ext _ _ fun _ => rfl)))
  right_inv c := by
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    rfl

/-- `pointEquiv` is natural in the `K`-space. -/
def pointIso : (point K).homotopyClasses ≅ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy :=
  NatIso.ofComponents (fun X => (pointEquiv X).toIso) fun _ =>
    ConcreteCategory.hom_ext _ _ fun a => by
      obtain ⟨f, rfl⟩ := Quot.exists_rep a
      rfl

/-- `[*, Y]^K ≃ π₀^K(Y)` for every orthogonal space `Y` (Definition 1.5.5 is `[A, Y]^K` at
`A = *`), through the stagewise bijections `[*, Y(ℝ^{d_m})]^K ≃ π₀(Y(ℝ^{d_m})^K)`. -/
theorem equivariantHomotopySet_point_equiv_piZero (U : CompleteUniverse 𝒰)
    (Y : OrthogonalSpace.{0}) : Nonempty (EquivariantHomotopySet U (point K) Y ≃ PiZero U Y) :=
  ⟨(HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (U.stages.obj Y) pointIso)).toEquiv⟩

/-- The canonical map `toUnderlyingHomotopySet` sends the class of a map `f` from `A` into the
`m`-th stage to the class of the composite of `f` with the colimit inclusion, a map
`A → Y(U_K)`. -/
theorem toUnderlyingHomotopySet_iota [HasColimitsOfShape ℕ (GSpaceCat.{0} K)]
    (U : CompleteUniverse 𝒰) (A : GSpaceCat.{0} K) (Y : OrthogonalSpace.{0}) (m : ℕ)
    (f : A ⟶ (U.stages.obj Y).obj m) :
    toUnderlyingHomotopySet U A Y (colimit.ι (U.stages.obj Y ⋙ A.homotopyClasses) m (Quot.mk _ f)) =
      Quot.mk _ (f ≫ Limits.colimit.ι (U.stages.obj Y) m) :=
  ConcreteCategory.congr_hom (colimit.ι_post (U.stages.obj Y) A.homotopyClasses m) _

/-- The canonical map is natural in the orthogonal space `Y`. -/
theorem toUnderlyingHomotopySet_natural [HasColimitsOfShape ℕ (GSpaceCat.{0} K)]
    (U : CompleteUniverse 𝒰) (A : GSpaceCat.{0} K) {Y Y' : OrthogonalSpace.{0}} (g : Y ⟶ Y')
    (x : EquivariantHomotopySet U A Y) :
    A.homotopyClasses.map (U.underlying.map g) (toUnderlyingHomotopySet U A Y x) =
      toUnderlyingHomotopySet U A Y'
        (colim.map (Functor.whiskerRight (U.stages.map g) A.homotopyClasses) x) := by
  obtain ⟨m, a, rfl⟩ := Types.jointly_surjective' x
  obtain ⟨f, rfl⟩ := Quot.exists_rep a
  refine ((congrArg (A.homotopyClasses.map (U.underlying.map g))
    (toUnderlyingHomotopySet_iota U A Y m f)).trans ?_).trans
      ((congrArg (toUnderlyingHomotopySet U A Y') (colimit.ι_map_apply _ m _)).trans
        (toUnderlyingHomotopySet_iota U A Y' m (f ≫ (U.stages.map g).app m))).symm
  exact congrArg (Quot.mk _) ((Category.assoc f (colimit.ι (U.stages.obj Y) m)
    (U.underlying.map g)).trans (congrArg (f ≫ ·) (colimit.ι_map (U.stages.map g) m)))

/-- For `V` a stage of `U_K` and `j` the identity, `⟨y⟩` is the class of `y` at that stage. -/
theorem fixedPointClass_stage (U : CompleteUniverse 𝒰) (Y : OrthogonalSpace.{0}) (m : ℕ)
    (y : (fixedPoints Set.univ).obj ((evalRep (U.rep m) (U.continuous_rep m)).obj Y)) :
    fixedPointClass U Y (U.rep m) (U.continuous_rep m) m (𝟙 _) (one_comm U m) y =
      Limits.colimit.ι (U.stages.obj Y ⋙ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy) m
        (ZerothHomotopy.mk y) :=
  congrArg (fun z => colimit.ι (U.stages.obj Y ⋙ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy) m
    (ZerothHomotopy.mk z)) (Subtype.ext (congrArg (fun ψ => ψ.hom y.1)
      (CategoryTheory.Functor.map_id Y.obj (⟨U.dim m⟩ : CoordLinearIsometryCat))))

/-- `⟨b⟩` for `b` a point of `constSpace Bool` decodes to `[b]`, whatever `V`, stage and `j`. -/
theorem decode_fixedPointClass (U : CompleteUniverse 𝒰) {n : ℕ} (ρ : K →* O(n))
    (hρ : Continuous ρ) (k : ℕ) (j : ℒ(n, U.dim k)) (hj : ∀ g, (U.rep k g).1 * j.1 = j.1 * (ρ g).1)
    (b : Bool) :
    decode U (TopCat.of Bool)
      (fixedPointClass U (constSpace (TopCat.of Bool)) ρ hρ k j hj ⟨b, fun _ _ => rfl⟩) =
      ZerothHomotopy.mk b :=
  decode_iota U _ k _

/-- `⟨true⟩ ≠ ⟨false⟩` in `π₀^K(constSpace Bool)`. -/
theorem fixedPointClass_bool_ne (U : CompleteUniverse 𝒰) {n : ℕ} (ρ : K →* O(n))
    (hρ : Continuous ρ) (k : ℕ) (j : ℒ(n, U.dim k))
    (hj : ∀ g, (U.rep k g).1 * j.1 = j.1 * (ρ g).1) :
    fixedPointClass U (constSpace (TopCat.of Bool)) ρ hρ k j hj ⟨true, fun _ _ => rfl⟩ ≠
      fixedPointClass U (constSpace (TopCat.of Bool)) ρ hρ k j hj ⟨false, fun _ _ => rfl⟩ :=
  fun h => zerothHomotopy_bool_ne ((decode_fixedPointClass U ρ hρ k j hj true).symm.trans
    ((congrArg (decode U _) h).trans (decode_fixedPointClass U ρ hρ k j hj false)))

/-- The restriction map along the identity is unique: its law determines it. -/
theorem restrictionMap_id_subsingleton (U : CompleteUniverse 𝒰) (Y : OrthogonalSpace.{0}) :
    Subsingleton (RestrictionMap U U (ContinuousMonoidHom.id K) Y) := by
  refine ⟨fun r s => ?_⟩
  obtain ⟨r, hr⟩ := r
  obtain ⟨s, hs⟩ := s
  congr
  funext x
  obtain ⟨m, a, rfl⟩ := Types.jointly_surjective' x
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
  exact (hr m m (𝟙 _) (one_comm U m) y).trans (hs m m (𝟙 _) (one_comm U m) y).symm

/-- The inverse of `decode`: `[x] ↦` the class of `x` at stage `0`. -/
noncomputable def encode (U : CompleteUniverse 𝒰) (T : TopCat.{0}) :
    ZerothHomotopy T → PiZero U (constSpace T) :=
  ZerothHomotopy.lift
    (fun x => colimit.ι (piZeroDiagram U T) 0 (ZerothHomotopy.mk (fixedPt U T 0 x)))
    fun _ _ p => congrArg _ (mk_fixedPt_eq U T 0 p)

/-- The restriction map `α^*` on `π₀(constSpace T)`, for every continuous `α : K → G`. -/
noncomputable def restrictionMapConst (UK : CompleteUniverse 𝒰) (UG : CompleteUniverse 𝒱)
    (α : K →ₜ* G) (T : TopCat.{0}) : RestrictionMap UK UG α (constSpace T) where
  toFun x := encode UK T (decode UG T x)
  map_class m k _ _ y :=
    (congrArg (encode UK T) (decode_iota UG T m y)).trans (iota_const UK T y.1 k)

/-- Every restriction map on `π₀(constSpace T)` commutes with `decode`, once every stage of `U_G`
embeds `K`-equivariantly into a stage of `U_K`: `decode ∘ α^* = decode`. -/
theorem restrictionMap_decode {UK : CompleteUniverse 𝒰} {UG : CompleteUniverse 𝒱} {α : K →ₜ* G}
    {T : TopCat.{0}} (hemb : ∀ m, ∃ k, ∃ j : ℒ(UG.dim m, UK.dim k),
      ∀ x, (UK.rep k x).1 * j.1 = j.1 * (UG.rep m (α x)).1)
    (r : RestrictionMap UK UG α (constSpace T)) :
    decode UK T ∘ r.toFun = decode UG T := by
  funext x
  obtain ⟨m, a, rfl⟩ := Types.jointly_surjective' x
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨k, j, hj⟩ := hemb m
  exact (congrArg (decode UK T) (r.map_class m k j hj y)).trans
    ((decode_iota UK T k _).trans (decode_iota UG T m y).symm)

/-- `c_g : H → H^g` agrees with Mathlib's `MulEquiv.subgroupMap (MulAut.conj g⁻¹) H`. -/
theorem conjugateHom_subgroupMap (H : Subgroup G) [IsTopologicalGroup G] (g : G) (h : H) :
    (H.conjugateHom g h : G) = MulEquiv.subgroupMap (MulAut.conj g⁻¹) H h :=
  show g⁻¹ * h * g = g⁻¹ * h * g⁻¹⁻¹ by rw [inv_inv]

/-- `c_1 : H → H^1` is the identity on elements. -/
theorem conjugateHom_one (H : Subgroup G) [IsTopologicalGroup G] (h : H) :
    (H.conjugateHom 1 h : G) = h :=
  show 1⁻¹ * (h : G) * 1 = h by simp only [inv_one, one_mul, mul_one]

/-- `g⋆ : π₀^{H^g} → π₀^H` on `π₀(constSpace T)` sends the class of `x` to the class of `x`. -/
theorem conjugationAction_const_toFun [IsTopologicalGroup G] (H : Subgroup G) (g : G)
    {𝕌 𝕍 : Type*} [NormedAddCommGroup 𝕌] [InnerProductSpace ℝ 𝕌] [NormedAddCommGroup 𝕍]
    [InnerProductSpace ℝ 𝕍] {𝒰 : CoordinateFree.GUniverse H 𝕌}
    {𝒱 : CoordinateFree.GUniverse (H.conjugate g) 𝕍} (UH : CompleteUniverse 𝒰)
    (UHg : CompleteUniverse 𝒱) (T : TopCat.{0}) (x : T) :
    (restrictionMapConst UH UHg (H.conjugateHom g) T :
      ConjugationAction H g UH UHg (constSpace T)).toFun
        (colimit.ι (piZeroDiagram UHg T) 0 (ZerothHomotopy.mk (fixedPt UHg T 0 x))) =
      colimit.ι (piZeroDiagram UH T) 0 (ZerothHomotopy.mk (fixedPt UH T 0 x)) :=
  congrArg (encode UH T) (decode_iota UHg T 0 (fixedPt UHg T 0 x))

/-- Conjugacy of homomorphisms is a congruence on compact Lie groups. -/
theorem conjugacyRel_congruence : Congruence CompactLieGroupCat.conjugacyRel where
  equivalence := ⟨fun _ => ⟨1, fun _ => by simp⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, fun x => by simp [h, mul_assoc]⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g * g', fun x => by simp [h, h', mul_assoc]⟩⟩
  comp_left {X Y _} f := fun ⟨a, h⟩ =>
    ⟨a, fun x => h (DFunLike.coe (F := X.carrier →ₜ* Y.carrier) f x)⟩
  comp_right {X Y Z f f'} g := fun ⟨a, h⟩ => ⟨DFunLike.coe (F := Y.carrier →ₜ* Z.carrier) g a,
    fun x => (congrArg (DFunLike.coe (F := Y.carrier →ₜ* Z.carrier) g) (h x)).trans
      (by rw [map_mul, map_mul, map_inv]; rfl)⟩

/-- The inner automorphism `x ↦ g⁻¹ x g` of `S₃` is conjugate to the identity. -/
theorem conjugacyRel_inner :
    CompactLieGroupCat.conjugacyRel (inner (Equiv.swap 0 1)) (𝟙 s3) :=
  ⟨(Equiv.swap 0 1)⁻¹, fun x => (by simp [mul_assoc] :
    x = (Equiv.swap (0 : Fin 3) 1)⁻¹⁻¹ * ((Equiv.swap 0 1)⁻¹ * x * (Equiv.swap 0 1)⁻¹⁻¹) *
      (Equiv.swap 0 1)⁻¹)⟩

/-- In `Rep`, the inner automorphism of `S₃` by a transposition is the identity. -/
theorem rep_inner_eq_id :
    (CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).map (inner (Equiv.swap 0 1)) =
      (CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).map (𝟙 s3) :=
  CategoryTheory.Quotient.sound _ conjugacyRel_inner

/-- In `Rep`, the identity of `C₂` and the trivial homomorphism remain different. -/
theorem rep_id_ne_trivial :
    (CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).map (𝟙 c2) ≠
      (CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).map trivialHom := by
  have := conjugacyRel_congruence
  rw [Ne, CategoryTheory.Quotient.functor_map_eq_iff]
  rintro ⟨a, h⟩
  have h1 : (1 : Multiplicative (ZMod 2)) = (a : Multiplicative (ZMod 2))⁻¹ *
      Multiplicative.ofAdd (1 : ZMod 2) * a := h (Multiplicative.ofAdd (1 : ZMod 2))
  rw [mul_comm _ (Multiplicative.ofAdd (1 : ZMod 2)), mul_assoc, inv_mul_cancel, mul_one] at h1
  exact absurd h1 (by decide)

/-- A `Rep`-functor sends the inner automorphism of `S₃` to the identity. -/
theorem repFunctor_map_inner (F : CompactLieGroupCat.RepFunctor.{0}) :
    F.map ((CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).map
      (inner (Equiv.swap 0 1))).op =
      𝟙 (F.obj (op
        ((CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).obj s3))) := by
  rw [rep_inner_eq_id]; simp

/-- The represented `Rep`-functor `Rep(-, C₂)` separates `id` from the trivial homomorphism. -/
theorem repFunctor_yoneda_ne :
    ((CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).map (𝟙 c2) :
      (yoneda.obj ((CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).obj c2) :
        CompactLieGroupCat.RepFunctor.{0}).obj
          (op ((CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).obj c2))) ≠
      (CategoryTheory.Quotient.functor CompactLieGroupCat.conjugacyRel).map trivialHom :=
  rep_id_ne_trivial

/-- `u_{K,V}` at a stage with `j` the identity is the class of the universal fixed point. -/
theorem tautologicalClass_stage (U : CompleteUniverse 𝒰) (m : ℕ) {L : OrthogonalSpace.{0}}
    (e : (evalRep (U.rep m) (U.continuous_rep m) ⋙ fixedPoints Set.univ ⋙
      forget TopCat).CorepresentableBy L) :
    tautologicalClass U (U.rep m) (U.continuous_rep m) e m (𝟙 _) (one_comm U m) =
      colimit.ι (U.stages.obj L ⋙ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy) m
        (ZerothHomotopy.mk (e.homEquiv (𝟙 L))) :=
  fixedPointClass_stage U L m _

/-- Universality: the map `L_{K,V} → Y` classifying `y ∈ Y(V)^K` sends `u_{K,V}` to `⟨y⟩`. -/
theorem tautologicalClass_universal (U : CompleteUniverse 𝒰) {n : ℕ} (ρ : K →* O(n))
    (hρ : Continuous ρ) {L : OrthogonalSpace.{0}}
    (e : (evalRep ρ hρ ⋙ fixedPoints Set.univ ⋙ forget TopCat).CorepresentableBy L) (m : ℕ)
    (j : ℒ(n, U.dim m)) (hj : ∀ g, (U.rep m g).1 * j.1 = j.1 * (ρ g).1) (Y : OrthogonalSpace.{0})
    (y : (fixedPoints Set.univ).obj ((evalRep ρ hρ).obj Y)) :
    colim.map (Functor.whiskerRight (U.stages.map (e.homEquiv.symm y))
      (fixedPoints Set.univ ⋙ TopCat.zerothHomotopy)) (tautologicalClass U ρ hρ e m j hj) =
      fixedPointClass U Y ρ hρ m j hj y := by
  have hy := e.homEquiv_comp (e.homEquiv.symm y) (𝟙 L)
  rw [Category.id_comp, Equiv.apply_symm_apply] at hy
  have h1 : y.1 = ((e.homEquiv.symm y).hom.app ⟨n⟩).hom (e.homEquiv (𝟙 L)).1 :=
    congrArg Subtype.val hy
  refine (colimit.ι_map_apply _ m _).trans (congrArg (fun z =>
    colimit.ι (U.stages.obj Y ⋙ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy) m
      (ZerothHomotopy.mk z)) (Subtype.ext ?_))
  exact (ConcreteCategory.congr_hom ((e.homEquiv.symm y).hom.naturality j) _).trans
    (congrArg (Y.obj.map j).hom h1.symm)

end OrthogonalSpace.EquivariantHomotopySet.Sanity
