import Canon.AlgebraicTopology.Quasicategory.Operad.Localization
import Canon.CategoryTheory.Triangulated.FiberCofiber

universe u

open CategoryTheory Limits MonoidalCategory
open MonoidalClosed CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace OperadLocalizationSanity

variable {C O : SSet.{u}}

/-- Restrict an `m`-simplex to its `j`-th vertex. -/
def vtxOf {S : SSet.{u}} {m : ℕ} (t : S _⦋m⦌) (j : Fin (m + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op t

/-- The map `Δ[m] ⟶ S` classifying a simplex takes the vertex `j` to `vtxOf _ j`. -/
theorem yonedaEquiv_symm_app_vtxOf
    {S : SSet.{u}} {m : ℕ} (t : S _⦋m⦌) (j : Fin (m + 1)) :
    (SSet.yonedaEquiv.symm t).app _ (stdSimplex.obj₀Equiv.symm j) = vtxOf t j :=
  rfl

/-- For the simplex classified by `g : Δ[m] ⟶ S`, vertices are computed by applying `g`
to the vertices of `Δ[m]`. -/
theorem vtxOf_yonedaEquiv
    {S : SSet.{u}} {m : ℕ} (g : Δ[m] ⟶ S) (j : Fin (m + 1)) :
    vtxOf (SSet.yonedaEquiv g) j = g.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtxOf, Equiv.symm_apply_apply]

/-- The face `δ 1` of an edge, its source, is the vertex numbered `0`. -/
theorem δ_one_eq_vtxOf {S : SSet.{u}} (w : S _⦋1⦌) :
    S.δ 1 w = vtxOf w 0 :=
  congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => S.map θ.op w) SimplexCategory.δ_one_eq_const

/-- The face `δ 0` of an edge, its target, is the vertex numbered `1`. -/
theorem δ_zero_eq_vtxOf {S : SSet.{u}} (w : S _⦋1⦌) :
    S.δ 0 w = vtxOf w 1 :=
  congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => S.map θ.op w) SimplexCategory.δ_zero_eq_const

/-- On vertices, the constant map at `p` takes the value `p`. -/
theorem const_app_zero {S T : SSet.{u}} (p : S _⦋0⦌) (q : T _⦋0⦌) :
    (const p : T ⟶ S).app _ q = p := by
  have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have hp : S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op p = p := by
    rw [hc, op_id, Functor.map_id_apply]
  exact hp

/-- Composites of simplicial maps act on simplices one factor after the other. -/
theorem comp_app_apply {P Q R : SSet.{u}}
    (φ : P ⟶ Q) (ψ : Q ⟶ R) {k : SimplexCategoryᵒᵖ} (s : P.obj k) :
    (φ ≫ ψ).app _ s = ψ.app _ (φ.app _ s) :=
  rfl

/-- A transformation `K : S × Δ¹ ⟶ T` has a component edge at each vertex `v`; the
vertices of that edge are the values at `v` of the two ends of `K`. -/
theorem vtx_component {S T : SSet.{u}}
    (K : S ⊗ Δ[1] ⟶ T) (v : S _⦋0⦌) (j : Fin 2) :
    vtxOf (SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ K)) j =
      (lift (𝟙 S) (const (stdSimplex.obj₀Equiv.symm j)) ≫ K).app _ v := by
  rw [vtxOf_yonedaEquiv]
  rw [comp_app_apply _ K, comp_app_apply _ K]
  refine congrArg (K.app _) (Prod.ext ?_ ?_)
  exacts [const_app_zero v (stdSimplex.obj₀Equiv.symm j),
    (const_app_zero (stdSimplex.obj₀Equiv.symm j) v).symm]

/-- A terminal simplicial set has at most one simplex in each dimension. -/
theorem simplex_eq_of_isTerminal {S : SSet.{u}} (hS : IsTerminal S)
    {m : ℕ} (s t : S _⦋m⦌) : s = t :=
  SSet.yonedaEquiv.symm.injective (hS.hom_ext _ _)

/-- Terminality passes to pullbacks when all three corners are terminal. -/
def isTerminalPullback {P Q R : SSet.{u}} (φ : P ⟶ R) (ψ : Q ⟶ R)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hR : IsTerminal R) :
    IsTerminal (pullback φ ψ) :=
  IsTerminal.ofUniqueHom
    (fun T => pullback.lift (hP.from T) (hQ.from T) (hR.hom_ext _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- Terminality passes to binary products. -/
def isTerminalTensor {P Q : SSet.{u}}
    (hP : IsTerminal P) (hQ : IsTerminal Q) : IsTerminal (P ⊗ Q) :=
  IsTerminal.ofUniqueHom
    (fun T => lift (hP.from T) (hQ.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- The internal hom into a terminal simplicial set is again terminal. -/
def isTerminalIhom (J : SSet.{u}) {S : SSet.{u}} (hS : IsTerminal S) :
    IsTerminal ((ihom J).obj S) :=
  IsTerminal.ofUniqueHom
    (fun _ => curry (hS.from _))
    (fun _ _ => uncurry_injective (hS.hom_ext _ _))

/-- Between any two vertices of a terminal simplicial set the mapping space is
terminal. -/
def isTerminalHomSpace {S : SSet.{u}} (hS : IsTerminal S) (v w : S _⦋0⦌) :
    IsTerminal (homSpace S v w) :=
  isTerminalPullback _ _ (isTerminalIhom Δ[1] hS) stdSimplex.isTerminalObj₀
    (isTerminalTensor hS hS)

/-- A diagram in a terminal simplicial set has a terminal space of cones. -/
def isTerminalConeSpace {J S : SSet.{u}} (hS : IsTerminal S) (d : J ⟶ S) :
    IsTerminal (coneSpace d) :=
  isTerminalPullback _ _ (isTerminalIhom J (isTerminalIhom Δ[1] hS)) hS
    (isTerminalTensor
      (isTerminalIhom J (isTerminalIhom Δ[0] hS))
      (isTerminalIhom J (isTerminalIhom Δ[0] hS)))

/-- A diagram in a terminal simplicial set has a terminal space of cocones. -/
def isTerminalCoconeSpace {J S : SSet.{u}} (hS : IsTerminal S) (d : J ⟶ S) :
    IsTerminal (coconeSpace d) :=
  isTerminalPullback _ _ (isTerminalIhom J (isTerminalIhom Δ[1] hS)) hS
    (isTerminalTensor
      (isTerminalIhom J (isTerminalIhom Δ[0] hS))
      (isTerminalIhom J (isTerminalIhom Δ[0] hS)))

/-- If `T` is terminal then `T ⟶ 𝟙_` is an isomorphism, hence a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) :
    trivialFibrations (toUnit T) := by
  have inv : IsIso (toUnit T) :=
    ⟨⟨hT.from _, hT.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

/-- In a terminal simplicial set any vertex is both initial and final. -/
theorem isZeroVertex_of_isTerminal {S : SSet.{u}} (hS : IsTerminal S) (v : S _⦋0⦌) :
    IsZeroVertex S v :=
  ⟨fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hS v w),
    fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hS w v)⟩

/-- Squares in a terminal simplicial set are automatically pullbacks. -/
theorem isPullbackSquare_of_isTerminal {S : SSet.{u}} (hS : IsTerminal S)
    {a b c d : S _⦋0⦌}
    {p : Edge a c} {q : Edge c d} {r : Edge a b} {s : Edge b d} {t : Edge a d}
    (upper : Edge.CompStruct p q t) (lower : Edge.CompStruct r s t) :
    IsPullbackSquare upper lower :=
  ⟨SSet.yonedaEquiv ((isTerminalConeSpace hS _).from Δ[0]),
    simplex_eq_of_isTerminal hS _ _, simplex_eq_of_isTerminal hS _ _,
    simplex_eq_of_isTerminal hS _ _, simplex_eq_of_isTerminal hS _ _,
    fun v => trivialFibrations_toUnit_of_isTerminal
      (isTerminalHomSpace (isTerminalConeSpace hS _) v _)⟩

/-- Squares in a terminal simplicial set are automatically pushouts. -/
theorem isPushoutSquare_of_isTerminal {S : SSet.{u}} (hS : IsTerminal S)
    {a b c d : S _⦋0⦌}
    {p : Edge a c} {q : Edge c d} {r : Edge a b} {s : Edge b d} {t : Edge a d}
    (upper : Edge.CompStruct p q t) (lower : Edge.CompStruct r s t) :
    IsPushoutSquare upper lower :=
  ⟨SSet.yonedaEquiv ((isTerminalCoconeSpace hS _).from Δ[0]),
    simplex_eq_of_isTerminal hS _ _, simplex_eq_of_isTerminal hS _ _,
    simplex_eq_of_isTerminal hS _ _, simplex_eq_of_isTerminal hS _ _,
    fun v => trivialFibrations_toUnit_of_isTerminal
      (isTerminalHomSpace (isTerminalCoconeSpace hS _) _ v)⟩

/-- The zero ∞-category, that is, any terminal simplicial set, is stable. -/
theorem isStableCategory_of_isTerminal {S : SSet.{u}} (hS : IsTerminal S) :
    IsStableCategory S where
  quasicategory := ⟨fun _ _ _ _ _ => ⟨hS.from _, hS.hom_ext _ _⟩⟩
  exists_zero := ⟨SSet.yonedaEquiv (hS.from Δ[0]), isZeroVertex_of_isTerminal hS _⟩
  exists_fiber := fun ⦃v _⦄ g =>
    ⟨v, v, .id v, g, .id v, g, .idComp g, .idComp g,
      isZeroVertex_of_isTerminal hS _, isPullbackSquare_of_isTerminal hS _ _⟩
  exists_cofiber := fun ⦃v w⦄ g =>
    ⟨v, w, .id v, g, .id w, g, .idComp g, .compId g,
      isZeroVertex_of_isTerminal hS _, isPushoutSquare_of_isTerminal hS _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ upper lower _ =>
    ⟨fun _ => isPushoutSquare_of_isTerminal hS upper lower,
      fun _ => isPullbackSquare_of_isTerminal hS upper lower⟩

/-- Each fibre of `𝟙 S` is a point. -/
def isTerminalFiberId {S : SSet.{u}} (v : S _⦋0⦌) :
    IsTerminal (fiber (𝟙 S) v) :=
  IsTerminal.ofIso stdSimplex.isTerminalObj₀ (asIso (pullback.snd (𝟙 S) _)).symm

/-- Edges of a terminal simplicial set are equivalences, since its homotopy category has
a single object and a single morphism. -/
theorem isEquivalenceEdge_of_isTerminal {S : SSet.{u}} (hS : IsTerminal S)
    (w : S _⦋1⦌) : IsEquivalenceEdge w := by
  have only (j : (SimplexCategory.Truncated 2)ᵒᵖ) : Unique (((truncation 2).obj S).obj j) :=
    { default := SSet.yonedaEquiv (X := S) (n := j.unop.obj) (hS.from _)
      uniq := fun _ =>
        (SSet.yonedaEquiv (X := S) (n := j.unop.obj)).symm.injective (hS.hom_ext _ _) }
  have oneObj : Subsingleton ((truncation 2).obj S).HomotopyCategory := inferInstance
  refine ⟨⟨eqToHom (oneObj.elim _ _), ?_, ?_⟩⟩
  all_goals exact Subsingleton.elim _ _

/-- With respect to an identity map, all edges are coCartesian. -/
theorem isCocartesianEdge_id {S : SSet.{u}} (w : S _⦋1⦌) :
    IsCocartesianEdge (𝟙 S) w :=
  fun _ _ bot _ sq => ⟨⟨{
    l := bot
    fac_left := by simpa using sq.w.symm
    fac_right := by simp }⟩⟩

/-- An endomorphism of `Δ[1]` acts on vertices through the edge it classifies. -/
lemma app_vertex (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (j : Fin 2) :
    stdSimplex.obj₀Equiv (g.app _ (stdSimplex.obj₀Equiv.symm j)) =
      (SSet.yonedaEquiv g : (Δ[1] : SSet.{u}) _⦋1⦌) j :=
  (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => stdSimplex.obj₀Equiv x)
    (vtxOf_yonedaEquiv g j)).symm

/-- No endomorphism of `Δ[1]` exchanges the two vertices, because simplices of `Δ[1]` are
monotone. -/
lemma no_reverse_edge (g : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (hz : g.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1)
    (ho : g.app _ (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 0) :
    False := by
  have w0 := app_vertex g 0
  have w1 := app_vertex g 1
  rw [hz, Equiv.apply_symm_apply] at w0
  rw [ho, Equiv.apply_symm_apply] at w1
  have zero_le_one' : (0 : Fin 2) ≤ 1 := by decide
  have ordered : (SSet.yonedaEquiv g : (Δ[1] : SSet.{u}) _⦋1⦌) 0 ≤ SSet.yonedaEquiv g 1 :=
    stdSimplex.monotone_apply _ zero_le_one'
  rw [← w0, ← w1] at ordered
  exact absurd ordered (by decide)

/-- The simplicial set without simplices. -/
def emptySSet : SSet.{u} :=
  (Functor.const _).obj PEmpty

/-- The unique map from the empty simplicial set to `T`. -/
def emptyTo (T : SSet.{u}) : emptySSet.{u} ⟶ T where
  app _ := TypeCat.ofHom fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- Suppose `ρ : T ⟶ Δ[1]` takes `v` to `1` and `w` to `0`. Then there is no edge from `v`
to `w`, so `Map(v, w)` is empty and does not map to the point by a trivial fibration. -/
lemma not_trivialFibrations_homSpace {T : SSet.{u}}
    (ρ : T ⟶ Δ[1]) (v w : T _⦋0⦌)
    (hv : ρ.app _ v = stdSimplex.obj₀Equiv.symm 1)
    (hw : ρ.app _ w = stdSimplex.obj₀Equiv.symm 0) :
    ¬ trivialFibrations (toUnit (T.homSpace v w)) := by
  intro hfib
  unfold SSet.trivialFibrations at hfib
  -- Lifting against `∅ ⟶ Δ[0]` produces a point of the mapping space.
  have hincl : MorphismProperty.monomorphisms SSet (emptyTo (Δ[0] : SSet.{u})) := by
    rw [MorphismProperty.monomorphisms.iff]
    rw [NatTrans.mono_iff_mono_app]
    intro j
    rw [mono_iff_injective]
    intro x
    exact PEmpty.elim x
  have lifts := hfib _ hincl
  have sq : CommSq (emptyTo (T.homSpace v w)) (emptyTo (Δ[0] : SSet.{u}))
      (toUnit _) (toUnit _) :=
    ⟨by ext _ x; exact PEmpty.elim x⟩
  obtain ⟨point⟩ : Nonempty (Δ[0] ⟶ T.homSpace v w) := ⟨sq.lift⟩
  unfold SSet.homSpace at point
  -- The pullback condition records the two ends of the corresponding edge.
  have both := congrArg (fun θ => point ≫ θ) pullback.condition
  have start := congrArg (fun θ => θ ≫ fst _ _) both
  have finish := congrArg (fun θ => θ ≫ snd _ _) both
  simp only [Category.assoc, lift_fst, lift_snd, SSet.comp_const] at start finish
  set arc := point ≫ pullback.fst _ _
  -- Uncurry the point to an honest edge of `T`.
  let bang := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  let path : (Δ[1] : SSet.{u}) ⟶ T :=
    lift (𝟙 Δ[1]) (bang ≫ arc) ≫ (ihom.ev Δ[1]).app T
  have value : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌,
      SSet.const x ≫ path = arc ≫ lift (SSet.const x) (𝟙 _) ≫ (ihom.ev Δ[1]).app T := by
    intro x
    simp only [path, ← Category.assoc]
    refine congrArg (fun θ => θ ≫ (ihom.ev Δ[1]).app T) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, Category.comp_id,
        SSet.comp_const]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, Category.comp_id,
        ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (SSet.const x ≫ bang) (𝟙 _), Category.id_comp]
  have c0 := (value _).trans start
  have c1 := (value _).trans finish
  rw [SSet.const_comp] at c0 c1
  have e0 := congrArg SSet.yonedaEquiv c0
  have e1 := congrArg SSet.yonedaEquiv c1
  simp only [SSet.yonedaEquiv_const] at e0 e1
  -- Its image under `ρ` would run from `1` to `0`.
  refine no_reverse_edge (path ≫ ρ) ?_ ?_
  · change ρ.app _ (path.app _ _) = _
    rw [e0, hv]
  · change ρ.app _ (path.app _ _) = _
    rw [e1, hw]

/-- No vertex of `Δ[1]` is a zero object, as `Map(1, 0)` is empty. -/
theorem not_isZeroVertex_stdSimplex_one
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) : ¬ IsZeroVertex Δ[1] v := by
  have noBack := not_trivialFibrations_homSpace (𝟙 (Δ[1] : SSet.{u}))
    (stdSimplex.obj₀Equiv.symm 1)
    (stdSimplex.obj₀Equiv.symm 0) rfl rfl
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  rintro ⟨fromV, toV⟩
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) j with rfl | rfl
  · exact noBack (toV _)
  · exact noBack (fromV _)

/-- `FinPointed.ofPartial g` acts on elements by `Option.bind`. -/
theorem toFun_ofPartial {a b : ℕ}
    (g : Fin a → Option (Fin b)) (o : Option (Fin a)) :
    (FinPointed.ofPartial g).hom.toFun o = o.bind g :=
  rfl

/-- The projection `ρ¹ : ⟨2⟩ → ⟨1⟩` is an inert map. -/
theorem inert_rho :
    FinPointed.inert (FinPointed.proj 2 0) := by
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨some 0, rfl, ?_⟩
  rintro (_ | l) hl
  · change none = _ at hl
    cases hl
  · simp only [FinPointed.proj, toFun_ofPartial, Option.bind_some] at hl
    split_ifs at hl with hz
    rw [hz]

/-- A vertex lies in `largestWith _ 0 P` precisely when it has the property `P`. -/
theorem mem_largestWith_zero_iff
    {S : SSet.{u}} {P : S _⦋0⦌ → Prop} (v : S _⦋0⦌) :
    v ∈ (Subcomplex.largestWith S 0 P).obj (op ⦋0⦌) ↔ P v := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
      Set.mem_sUnion] at hv
    obtain ⟨_, ⟨K, hK, rfl⟩, hvK⟩ := hv
    exact hK v hvK
  · suffices below : Subcomplex.ofSimplex v ≤ Subcomplex.largestWith S 0 P from
      below _ (Subcomplex.mem_ofSimplex_obj v)
    refine le_sSup fun w hw => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hw
    obtain ⟨θ, rfl⟩ := hw
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    simpa only [op_id, Functor.map_id_apply] using hv

/-- `Fin∗` has no inert map `⟨0⟩ → ⟨1⟩`, since only `∗` could be sent to `1`. -/
theorem not_inert_of_zero {s t : FinPointed} (φ : s ⟶ t)
    (hs : s = FinPointed.of 0) (ht : t = FinPointed.of 1) :
    ¬ FinPointed.inert φ := by
  subst hs
  subst ht
  intro hφ
  rcases hφ 0 with ⟨_ | l, hl, -⟩
  · exact Option.some_ne_none _ (φ.hom.map_point.symm.trans hl).symm
  · exact l.elim0

/-- An edge of `N(Fin∗)` whose initial vertex is `⟨k⟩` is a map out of `⟨k⟩`. -/
theorem left_eq {w : finPointedNerve.{u} _⦋1⦌} {k : ℕ}
    (hw : finPointedNerve.δ 1 w = finStarVertex k) :
    w.down.left = FinPointed.of k :=
  congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => v.down.obj 0) hw

/-- An edge of `N(Fin∗)` whose final vertex is `⟨k⟩` is a map into `⟨k⟩`. -/
theorem right_eq {w : finPointedNerve.{u} _⦋1⦌} {k : ℕ}
    (hw : finPointedNerve.δ 0 w = finStarVertex k) :
    w.down.right = FinPointed.of k :=
  congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => v.down.obj 0) hw

/-- The edge `ρ¹` starts at `⟨2⟩`. -/
theorem δ_one_rho : finPointedNerve.{u}.δ 1 (finStarEdge (FinPointed.proj 2 0)) =
    finStarVertex 2 :=
  ULift.ext _ _ <| ComposableArrows.ext₀ rfl

/-- The edge `ρ¹` ends at `⟨1⟩`. -/
theorem δ_zero_rho : finPointedNerve.{u}.δ 0 (finStarEdge (FinPointed.proj 2 0)) =
    finStarVertex 1 :=
  ULift.ext _ _ <| ComposableArrows.ext₀ rfl

/-- In a terminal simplicial set, any three vertices form a cofiber sequence. -/
theorem isCofiberSequenceOf_of_isTerminal {S : SSet.{u}} (hS : IsTerminal S)
    (v₀ v₁ v₂ : S _⦋0⦌) :
    IsCofiberSequenceOf S v₀ v₁ v₂ := by
  obtain ⟨rfl, rfl⟩ : v₁ = v₀ ∧ v₂ = v₀ :=
    ⟨simplex_eq_of_isTerminal hS _ _, simplex_eq_of_isTerminal hS _ _⟩
  refine ⟨_, .id _, .id _, .id _, .id _, .id _, .idComp _, .idComp _, ?_, ?_⟩
  · exact isZeroVertex_of_isTerminal hS _
  · exact isPushoutSquare_of_isTerminal hS _ _

/-- If `C^⊗_s` has a vertex, then an edge `w` with a fibre transport out of `C^⊗_s` has
source `s`. -/
theorem src_eq_of_isFibreTransport
    {q : C ⟶ O} {w : O _⦋1⦌} {s t : O _⦋0⦌} {T : fiber q s ⟶ fiber q t}
    (hT : IsFibreTransport q w T) (v : (fiber q s) _⦋0⦌) :
    O.δ 1 w = s := by
  obtain ⟨K, hK, -, hq, -⟩ := hT
  have over_s : pullback.fst q (const (X := Δ[0]) s) ≫ q = const (X := fiber q s) s := by
    rw [pullback.condition, comp_const _ s]
  have over_src : pullback.fst q (const (X := Δ[0]) s) ≫ q =
      const (X := fiber q s) ((yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [← hK, Category.assoc, hq, lift_snd_assoc, const_comp]
  have at_v := congrArg (fun θ => θ.app _ v) (over_s.symm.trans over_src)
  simp only [const_app_zero] at at_v
  rw [δ_one_eq_vtxOf, ← yonedaEquiv_symm_app_vtxOf]
  exact at_v.symm

/-- If `C^⊗_s` has a vertex, then an edge `w` with a fibre transport
`T : C^⊗_s → C^⊗_t` has target `t`. -/
theorem tgt_eq_of_isFibreTransport
    {q : C ⟶ O} {w : O _⦋1⦌} {s t : O _⦋0⦌} {T : fiber q s ⟶ fiber q t}
    (hT : IsFibreTransport q w T) (v : (fiber q s) _⦋0⦌) :
    O.δ 0 w = t := by
  obtain ⟨K, -, hK, hq, -⟩ := hT
  have over_t : T ≫ pullback.fst q (const (X := Δ[0]) t) ≫ q = const (X := fiber q s) t := by
    rw [pullback.condition, comp_const _ t, comp_const _ t]
  have over_tgt : T ≫ pullback.fst q (const (X := Δ[0]) t) ≫ q =
      const (X := fiber q s) ((yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [← Category.assoc, ← hK, Category.assoc, hq, lift_snd_assoc, const_comp]
  have at_v := congrArg (fun θ => θ.app _ v) (over_t.symm.trans over_tgt)
  simp only [const_app_zero] at at_v
  rw [δ_zero_eq_vtxOf, ← yonedaEquiv_symm_app_vtxOf]
  exact at_v.symm

/-- `Δ[n]` has a vertex for each `j` in `Fin (n + 1)`. -/
abbrev vtx {n : ℕ} (j : Fin (n + 1)) :
    (Δ[n] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm j

/-- Two maps into `Δ[m]` that agree on vertices are equal. -/
theorem hom_ext_stdSimplex {S : SSet.{u}} {m : ℕ} {φ ψ : S ⟶ Δ[m]}
    (agree : ∀ v : S _⦋0⦌, φ.app _ v = ψ.app _ v) : φ = ψ := by
  ext ⟨e⟩ s
  refine SSet.stdSimplex.ext _ _ fun r => ?_
  have hr := congrArg (fun v : (Δ[m] : SSet.{u}) _⦋0⦌ => v 0)
    (agree (S.map (SimplexCategory.const ⦋0⦌ e r).op s))
  simp only [NatTrans.naturality_apply] at hr
  exact hr

/-- Maps `Δ[k] ⟶ Δ[m]` preserve the order of the vertices. -/
theorem stdSimplex_le_of_hom {k m : ℕ} (φ : (Δ[k] : SSet.{u}) ⟶ Δ[m])
    {a b : Fin (k + 1)} (hab : a ≤ b) :
    φ.app _ (vtx a) 0 ≤ φ.app _ (vtx b) 0 := by
  have as_face (r : Fin (k + 1)) : (vtx r : (Δ[k] : SSet.{u}) _⦋0⦌) =
      Δ[k].map (SimplexCategory.const ⦋0⦌ ⦋k⦌ r).op (SSet.yonedaEquiv (𝟙 _)) := by
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i
    rfl
  rw [as_face a, as_face b, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact stdSimplex.monotone_apply (φ.app _ (SSet.yonedaEquiv (𝟙 _))) hab

/-- Under Yoneda, the degenerate edge at `v` becomes the map `Δ[1] ⟶ S` constant at
`v`. -/
theorem yonedaEquiv_symm_σ {S : SSet.{u}} (v : S _⦋0⦌) :
    SSet.yonedaEquiv.symm (S.σ 0 v) = const v := by
  refine (Equiv.symm_apply_eq _).2 ?_
  rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)) v, stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const]

/-- The map `P ⟶ S^J` constant at the vertex that corresponds to `G : J × Δ⁰ ⟶ S` uncurries to
`G` precomposed with the projection `J × P ⟶ J × Δ⁰`. -/
theorem uncurry_const {J S P : SSet.{u}} (G : J ⊗ Δ[0] ⟶ S) :
    uncurry (const (SSet.yonedaEquiv (curry G)) : P ⟶ (ihom J).obj S) =
      J ◁ stdSimplex.isTerminalObj₀.from P ≫ G := by
  have factored : (const (SSet.yonedaEquiv (curry G)) : P ⟶ (ihom J).obj S) =
      stdSimplex.isTerminalObj₀.from P ≫ curry G := by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from P), ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  rw [factored, uncurry_natural_left, uncurry_curry]

/-- The vertices `vtx j` exhaust those of `Δ[m]`. -/
theorem stdSimplex_vtx_eq {m : ℕ} (v : (Δ[m] : SSet.{u}) _⦋0⦌) :
    v = vtx (stdSimplex.obj₀Equiv v) :=
  (stdSimplex.obj₀Equiv.symm_apply_apply v).symm

/-- The only vertex of `Δ[0]` is `vtx 0`. -/
theorem stdSimplex_zero_eq (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    v = vtx 0 :=
  simplex_eq_of_isTerminal stdSimplex.isTerminalObj₀ _ _

/-- The coface `δ⁰ : Δ[0] ⟶ Δ[1]` has value `1`. -/
theorem stdSimplex_δ_zero_app (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ v = vtx 1 := by
  obtain rfl := stdSimplex_zero_eq v
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  rfl

/-- The first projection of `N(Fin∗) × Δ¹`; each of its fibres is a copy of `Δ¹`. -/
abbrev fstOne :
    finPointedNerve.{u} ⊗ Δ[1] ⟶ finPointedNerve.{u} :=
  fst _ _

/-- The second projection, restricted to a fibre of `fstOne`. -/
abbrev coordOne (Y : finPointedNerve.{u} _⦋0⦌) :
    fiber fstOne.{u} Y ⟶ Δ[1] :=
  pullback.fst _ _ ≫ snd _ _

/-- The pair `(Y, j)`, as a vertex of the fibre of `fstOne` at `Y`. -/
def fiberVertex (Y : finPointedNerve.{u} _⦋0⦌) (j : Fin 2) :
    (fiber fstOne.{u} Y) _⦋0⦌ :=
  SSet.yonedaEquiv
    (pullback.lift (lift (const Y) (const (vtx j))) (𝟙 _) (by simp [fstOne]))

/-- `coordOne` sends `(Y, j)` to the vertex `j`. -/
theorem coordOne_fiberVertex (Y : finPointedNerve.{u} _⦋0⦌) (j : Fin 2) :
    (coordOne Y).app _ (fiberVertex Y j) = vtx j := by
  unfold fiberVertex
  rw [← SSet.yonedaEquiv_comp, coordOne, pullback.lift_fst_assoc, lift_snd,
    SSet.yonedaEquiv_const]

/-- The fibres of `𝟙 : N(Fin∗) → N(Fin∗)` are points, and this is their zero family of
t-structures, with `C_{≥0} = C_{≤0} = C = 0`. -/
def trivialTStructure : FibrewiseTStructure (𝟙 finPointedNerve.{u})
    (𝟙 finPointedNerve.{u}) where
  connective _ := True
  coconnective _ := True
  stable Y _ := isStableCategory_of_isTerminal (isTerminalFiberId Y)
  closed _ _ _ _ := ⟨id, id⟩
  shift _ _ _ _ _ _ _ := ⟨id, id⟩
  orthogonal Y _ _ _ _ _ _ _ _ _ :=
    trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace (isTerminalFiberId Y) _ _)
  truncation Y v _ := ⟨v, v, v, v, trivial,
    isCofiberSequenceOf_of_isTerminal (isTerminalFiberId Y) _ _ _,
    isZeroVertex_of_isTerminal (isTerminalFiberId Y) _,
    isCofiberSequenceOf_of_isTerminal (isTerminalFiberId Y) _ _ _, trivial⟩

/-- Each point fibre of `𝟙 : N(Fin∗) → N(Fin∗)`, localized by its identity functor. -/
def idLocalization : FibrewiseLocalization (𝟙 finPointedNerve.{u})
    (𝟙 finPointedNerve.{u}) where
  functor _ _ := 𝟙 _
  unit _ _ := fst _ _
  unit_zero _ _ := lift_fst _ _
  unit_one _ _ := lift_fst _ _
  isEquivalence_functor_unit Y _ _ := isEquivalenceEdge_of_isTerminal (isTerminalFiberId Y) _
  isEquivalence_unit_functor Y _ _ := isEquivalenceEdge_of_isTerminal (isTerminalFiberId Y) _

/-- Degenerate case: in the commutative ∞-operad, the full suboperad on the empty subcategory
still contains `⟨0⟩`, the empty sum.
Catalogue: ht-con-full-suboperad-d-spanned-by-a-full-subcategory-d. -/
theorem mem_fullSuboperad_empty_zero : finStarVertex.{u} 0 ∈
    (fullSuboperad (𝟙 finPointedNerve.{u}) fun _ => False).obj (op ⦋0⦌) := by
  refine (mem_largestWith_zero_iff _).2 fun w start hw finish => ?_
  exact not_inert_of_zero _ (left_eq start) (right_eq finish) hw.1

/-- Non-instance: the full suboperad on the empty subcategory omits `⟨2⟩ = ⟨1⟩ ⊕ ⟨1⟩`, because
the inert edge `ρ¹` leads from `⟨2⟩` to an object outside the subcategory.
Catalogue: ht-con-full-suboperad-d-spanned-by-a-full-subcategory-d. -/
theorem not_mem_fullSuboperad_empty_two : finStarVertex.{u} 2 ∉
    (fullSuboperad (𝟙 finPointedNerve.{u}) fun _ => False).obj (op ⦋0⦌) := by
  intro inside
  exact (mem_largestWith_zero_iff _).1 inside _ δ_one_rho
    ⟨inert_rho, isCocartesianEdge_id _⟩ δ_zero_rho

/-- Degenerate case: any three vertices of `Δ[0]`, the zero ∞-category, form a cofiber sequence.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem isCofiberSequenceOf_stdSimplex_zero
    (v₀ v₁ v₂ : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsCofiberSequenceOf Δ[0] v₀ v₁ v₂ :=
  isCofiberSequenceOf_of_isTerminal stdSimplex.isTerminalObj₀ _ _ _

/-- Non-instance: there are no cofiber sequences in `Δ[1]`, as it lacks a zero object.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem not_isCofiberSequenceOf_stdSimplex_one
    (v₀ v₁ v₂ : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ¬ IsCofiberSequenceOf Δ[1] v₀ v₁ v₂ := by
  rintro ⟨o, _, _, _, _, _, _, _, ho, _⟩
  exact not_isZeroVertex_stdSimplex_one o ho

/-- Characterisation: `IsCofiberSequenceOf` says that some choice of edges and 2-simplices makes a
square that is a cofiber sequence in the library's sense, `SSet.IsCofiberSequence`
(`Canon.CategoryTheory.Triangulated.FiberCofiber`, qt-def-cofiber-sequence).
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem isCofiberSequenceOf_iff (S : SSet.{u}) (v₀ v₁ v₂ : S _⦋0⦌) :
    IsCofiberSequenceOf S v₀ v₁ v₂ ↔
      ∃ (o : S _⦋0⦌) (p : Edge v₀ o) (q : Edge o v₂)
        (r : Edge v₀ v₁) (s : Edge v₁ v₂) (t : Edge v₀ v₂)
        (upper : Edge.CompStruct p q t) (lower : Edge.CompStruct r s t),
        IsCofiberSequence upper lower :=
  Iff.rfl

/-- Degenerate case: on the point fibres of `𝟙 : N(Fin∗) → N(Fin∗)` there is a family of
t-structures in which every object is both connective and coconnective.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem exists_fibrewiseTStructure_top : ∃ τ : FibrewiseTStructure
    (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u}),
      ∀ v, τ.connective v ∧ τ.coconnective v := by
  refine ⟨trivialTStructure, fun _ => ?_⟩
  exact ⟨trivial, trivial⟩

/-- Non-instance: `fst : N(Fin∗) × Δ¹ → N(Fin∗)` admits no family of t-structures. Its fibres are
`Δ¹`, which violates `stable` for want of a zero object: if `o` were one, then `Map(1, o)` (when
`o` has coordinate `0`) or `Map(o, 0)` (when it has coordinate `1`) would be contractible, but
these spaces are empty.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem isEmpty_fibrewiseTStructure_fstOne : IsEmpty
    (FibrewiseTStructure (𝟙 finPointedNerve.{u}) fstOne.{u}) := by
  refine ⟨fun τ => ?_⟩
  let Y := finStarVertex.{u} 1
  obtain ⟨o, fromO, toO⟩ := (τ.stable Y rfl).exists_zero
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, (coordOne Y).app _ o = vtx i := ⟨_, stdSimplex_vtx_eq _⟩
  rcases (show ∀ r : Fin 2, r = 0 ∨ r = 1 by decide) i with rfl | rfl
  · exact not_trivialFibrations_homSpace (coordOne Y) (fiberVertex Y 1) o
      (coordOne_fiberVertex Y 1) hi (toO _)
  · exact not_trivialFibrations_homSpace (coordOne Y) o (fiberVertex Y 0) hi
      (coordOne_fiberVertex Y 0) (fromO _)

/-- Characterisation (truncation): for any family of t-structures on `𝟙 : N(Fin∗) → N(Fin∗)`,
connective vertices exist; indeed `(C_{⟨1⟩})_{≥0}` is nonempty.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem FibrewiseTStructure.exists_connective (τ : FibrewiseTStructure
    (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u})) :
    ∃ v, τ.connective v := by
  obtain ⟨_, _, _, _, conn, _⟩ := τ.truncation (finStarVertex 1)
    (yonedaEquiv ((isTerminalFiberId _).from Δ[0])) rfl
  exact ⟨_, conn⟩

/-- Characterisation (truncation): for any family of t-structures on `𝟙 : N(Fin∗) → N(Fin∗)`,
coconnective vertices exist.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem FibrewiseTStructure.exists_coconnective (τ : FibrewiseTStructure
    (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u})) :
    ∃ v, τ.coconnective v := by
  obtain ⟨_, _, _, _, _, _, _, _, coconn⟩ := τ.truncation (finStarVertex 1)
    (yonedaEquiv ((isTerminalFiberId _).from Δ[0])) rfl
  exact ⟨_, coconn⟩

/-- Degenerate case: anything in `C^⊗` sitting over `⟨0⟩` belongs to `C^⊗_{≥0}`.
Catalogue: ht-con-full-suboperad-c-0-of-connective-objects. -/
theorem mem_connectiveSuboperad_of_zero {E B : SSet.{u}}
    {b : B ⟶ finPointedNerve.{u}} {q : E ⟶ B} (τ : FibrewiseTStructure b q)
    (v : E _⦋0⦌) (hv : b.app _ (q.app _ v) = finStarVertex 0) :
    v ∈ τ.connectiveSuboperad.obj (op ⦋0⦌) := by
  refine (mem_largestWith_zero_iff _).2 fun w start hw finish => ?_
  exfalso
  refine not_inert_of_zero _ (left_eq ?_) (right_eq ?_) hw.1
  · rw [← δ_naturality_apply, start]
    exact hv
  · rw [← δ_naturality_apply]
    exact finish

/-- Characterisation: for `𝟙 : N(Fin∗) → N(Fin∗)`, the vertex `⟨2⟩ = ⟨1⟩ ⊕ ⟨1⟩` belongs to
`C^⊗_{≥0}` exactly when `⟨1⟩` is connective.
Catalogue: ht-con-full-suboperad-c-0-of-connective-objects. -/
theorem mem_connectiveSuboperad_two_iff (τ : FibrewiseTStructure
    (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u})) :
    finStarVertex 2 ∈ τ.connectiveSuboperad.obj (op ⦋0⦌) ↔
      τ.connective (finStarVertex 1) := by
  refine ⟨fun inside => ?_, fun conn => ?_⟩
  · have image := (mem_largestWith_zero_iff _).1 inside _ δ_one_rho (by
      rw [Category.comp_id]
      exact ⟨inert_rho, isCocartesianEdge_id _⟩) δ_zero_rho
    rwa [δ_zero_rho] at image
  · refine (mem_largestWith_zero_iff _).2 fun w _ _ finish => ?_
    have target : finPointedNerve.δ 0 w = finStarVertex 1 := finish
    rw [target]
    exact conn

/-- Characterisation (nullary operations): compatibility forces units to be connective, a unit
being the endpoint of a coCartesian lift of a multimorphism that starts over `⟨0⟩`.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem FibrewiseTStructure.IsCompatible.connective_unit {E B : SSet.{u}}
    {b : B ⟶ finPointedNerve.{u}} {q : E ⟶ B} {τ : FibrewiseTStructure b q}
    (compat : τ.IsCompatible) (w : E _⦋1⦌) (lifted : IsCocartesianEdge q w)
    (multi : IsMultimorphism b (q.app _ w))
    (source : b.app _ (q.app _ (E.δ 1 w)) = finStarVertex 0) :
    τ.connective (E.δ 0 w) := by
  refine compat w lifted multi 0 source Fin.elim0 fun i => ?_
  exact Fin.elim0 i

/-- Degenerate case: compatibility is automatic once all vertices are connective.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem FibrewiseTStructure.isCompatible_of_connective {E B : SSet.{u}}
    {b : B ⟶ finPointedNerve.{u}} {q : E ⟶ B} (τ : FibrewiseTStructure b q)
    (conn : ∀ v, τ.connective v) : τ.IsCompatible :=
  fun _ _ _ _ _ _ _ => conn _

/-- Degenerate case: `trivialTStructure`, the zero family on the point fibres of
`𝟙 : N(Fin∗) → N(Fin∗)`, is compatible (this concerns that particular witness).
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem trivialTStructure_isCompatible :
    (trivialTStructure.{u}).IsCompatible :=
  FibrewiseTStructure.isCompatible_of_connective trivialTStructure
    fun _ => True.intro

/-- Restricting a vertex of `N(Fin∗)` along the constant map `⦋0⦌ → ⦋0⦌`, which is the
identity, changes nothing. -/
theorem finPointedNerve_map_const_zero (Y : finPointedNerve.{u} _⦋0⦌) :
    finPointedNerve.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op Y = Y := by
  have collapse : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [collapse, op_id, Functor.map_id_apply]

/-- On the point fibres of `𝟙 : N(Fin∗) → N(Fin∗)`, the family of t-structures in which
`c` is connective only for `c = ⟨1⟩` (so `⟨0⟩`, `⟨2⟩`, … are not). This is allowed because the
axioms only test the predicate at the colour `⟨1⟩`. -/
def unitTStructure : FibrewiseTStructure (𝟙 finPointedNerve.{u})
    (𝟙 finPointedNerve.{u}) where
  connective c := c = finStarVertex 1
  coconnective _ := True
  stable Y hY := trivialTStructure.stable Y hY
  closed Y w hY _ := by
    refine ⟨fun _ => ?_, id⟩
    have lies := congrArg (fun φ => φ.app (op ⦋0⦌) ((fiber (𝟙 _) Y).δ 0 w))
      (pullback.condition (f := 𝟙 finPointedNerve.{u})
        (g := const (X := Δ[0]) Y))
    simp only [Category.comp_id, comp_const, const_app] at lies
    exact lies.trans ((finPointedNerve_map_const_zero Y).trans hY)
  shift Y v₀ o v₁ hY _ _ := by
    refine ⟨fun _ => ?_, id⟩
    have lies := congrArg (fun φ => φ.app (op ⦋0⦌) v₁)
      (pullback.condition (f := 𝟙 finPointedNerve.{u})
        (g := const (X := Δ[0]) Y))
    simp only [Category.comp_id, comp_const, const_app] at lies
    exact lies.trans ((finPointedNerve_map_const_zero Y).trans hY)
  orthogonal Y v₀ v₁ o v₂ hY _ _ :=
    trivialTStructure.orthogonal Y v₀ v₁ o v₂ hY trivial trivial
  truncation Y v hY := by
    obtain ⟨v₀, v₁, o, v₂, -, cof, isZero, cof', -⟩ := trivialTStructure.truncation Y v hY
    have lies := congrArg (fun φ => φ.app (op ⦋0⦌) v₀)
      (pullback.condition (f := 𝟙 finPointedNerve.{u})
        (g := const (X := Δ[0]) Y))
    simp only [Category.comp_id, comp_const, const_app] at lies
    refine ⟨v₀, v₁, o, v₂, ?_, cof, isZero, cof', trivial⟩
    exact lies.trans ((finPointedNerve_map_const_zero Y).trans hY)

/-- Instance: `unitTStructure`, whose single connective vertex is `⟨1⟩`, is compatible on the
point fibres of `𝟙 : N(Fin∗) → N(Fin∗)` (this concerns that particular witness).
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem unitTStructure_isCompatible : (unitTStructure.{u}).IsCompatible := by
  intro _ _ multi _ _ _ _
  exact multi.2

/-- Discrimination: under `unitTStructure` the vertex `⟨2⟩ = ⟨1⟩ ⊕ ⟨1⟩` belongs to `C^⊗_{≥0}`
without being connective itself; testing compatibility at the source of the active map
`⟨2⟩ → ⟨1⟩` would therefore give the wrong answer.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
theorem unitTStructure_two : finStarVertex 2 ∈
      (unitTStructure.{u}).connectiveSuboperad.obj (op ⦋0⦌) ∧
    ¬ (unitTStructure.{u}).connective (finStarVertex 2) := by
  refine ⟨(mem_connectiveSuboperad_two_iff _).2 rfl, fun same => ?_⟩
  have objects := congrArg (fun y : finPointedNerve.{u} _⦋0⦌ => y.down.obj 0) same
  have sizes : (2 : ℕ) = 1 := objects
  exact absurd sizes (by decide)

/-- Degenerate case on the concrete witness: under `unitTStructure` the empty sum `⟨0⟩` belongs
to `C^⊗_{≥0}` although it is not a connective vertex.
Catalogue: ht-con-full-suboperad-c-0-of-connective-objects. -/
theorem unitTStructure_zero : finStarVertex 0 ∈
      (unitTStructure.{u}).connectiveSuboperad.obj (op ⦋0⦌) ∧
    ¬ (unitTStructure.{u}).connective (finStarVertex 0) := by
  refine ⟨mem_connectiveSuboperad_of_zero _ _ rfl, fun same => ?_⟩
  have objects := congrArg (fun y : finPointedNerve.{u} _⦋0⦌ => y.down.obj 0) same
  have sizes : (0 : ℕ) = 1 := objects
  exact absurd sizes (by decide)

/-- Characterisation: `c` is the source of the unit edge `α_c : c → L_X(c)`.
Catalogue: ht-def-family-of-localization-functors-compatible-with-an-o-monoida. -/
theorem FibrewiseLocalization.δ_one_unit {E B : SSet.{u}}
    {b : B ⟶ finPointedNerve.{u}} {q : E ⟶ B} (loc : FibrewiseLocalization b q)
    (Y : B _⦋0⦌) (hY : b.app _ Y = finStarVertex 1) (v : (fiber q Y) _⦋0⦌) :
    (fiber q Y).δ 1 (yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ loc.unit Y hY)) = v := by
  rw [δ_one_eq_vtxOf, vtx_component]
  have source := congrArg (fun ψ => ψ.app _ v) (loc.unit_zero Y hY)
  exact source

/-- Characterisation: `L_X(c)` is the target of the unit edge `α_c : c → L_X(c)`.
Catalogue: ht-def-family-of-localization-functors-compatible-with-an-o-monoida. -/
theorem FibrewiseLocalization.δ_zero_unit {E B : SSet.{u}}
    {b : B ⟶ finPointedNerve.{u}} {q : E ⟶ B} (loc : FibrewiseLocalization b q)
    (Y : B _⦋0⦌) (hY : b.app _ Y = finStarVertex 1) (v : (fiber q Y) _⦋0⦌) :
    (fiber q Y).δ 0 (yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ loc.unit Y hY)) =
      (loc.functor Y hY).app _ v := by
  rw [δ_zero_eq_vtxOf, vtx_component]
  have target := congrArg (fun ψ => ψ.app _ v) (loc.unit_one Y hY)
  exact target

/-- Non-instance: the projection `fst : N(Fin∗) × Δ¹ → N(Fin∗)` has fibres `Δ¹`, and no family of
localization functors on them can have all `L_X` constant at `0`: at `c = 1` the unit
`α_c : c → L_X(c)` would be an edge of `Δ¹` running from `1` to `0`.
Catalogue: ht-def-family-of-localization-functors-compatible-with-an-o-monoida. -/
theorem not_exists_fibrewiseLocalization_const_zero : ¬ ∃ loc : FibrewiseLocalization
    (𝟙 finPointedNerve.{u}) fstOne.{u}, ∀ Y hY (v : (fiber fstOne.{u} Y) _⦋0⦌),
      (coordOne Y).app _ ((loc.functor Y hY).app _ v) = vtx 0 := by
  rintro ⟨loc, collapses⟩
  let Y := finStarVertex.{u} 1
  let v := fiberVertex Y 1
  -- the unit at `v`, first as an edge of the fibre and then in the `Δ¹`-coordinate
  let γ : (Δ[1] : SSet.{u}) ⟶ fiber fstOne.{u} Y :=
    lift (const v) (𝟙 Δ[1]) ≫ loc.unit Y rfl
  let κ : (Δ[1] : SSet.{u}) ⟶ Δ[1] := γ ≫ coordOne Y
  have γ₀ : γ.app _ (vtx 0) = v := by
    have source := FibrewiseLocalization.δ_one_unit loc Y rfl v
    rw [δ_one_eq_vtxOf, vtxOf_yonedaEquiv] at source
    exact source
  have γ₁ : γ.app _ (vtx 1) = (loc.functor Y rfl).app _ v := by
    have target := FibrewiseLocalization.δ_zero_unit loc Y rfl v
    rw [δ_zero_eq_vtxOf, vtxOf_yonedaEquiv] at target
    exact target
  have κ₀ : κ.app _ (vtx 0) = vtx 1 := by
    change (coordOne Y).app _ (γ.app _ (vtx 0)) = _
    rw [γ₀]
    exact coordOne_fiberVertex Y 1
  have κ₁ : κ.app _ (vtx 1) = vtx 0 := by
    change (coordOne Y).app _ (γ.app _ (vtx 1)) = _
    rw [γ₁]
    exact collapses _ _ _
  have order := stdSimplex_le_of_hom κ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
  rw [κ₀, κ₁] at order
  exact absurd order (by decide)

/-- Characterisation (nullary operations): if the family is compatible and `⊗_f` is a tensor
functor whose source fibre lies over `⟨0⟩`, there are no inert transports to colours to check, so
`⊗_f(g)` is an `L_Y`-equivalence for every `g`.
Catalogue: ht-def-family-of-localization-functors-compatible-with-an-o-monoida. -/
theorem FibrewiseLocalization.IsCompatible.nullary {E B : SSet.{u}}
    {b : B ⟶ finPointedNerve.{u}} {q : E ⟶ B} {loc : FibrewiseLocalization b q}
    (compat : loc.IsCompatible) {w : B _⦋1⦌} {X Y : B _⦋0⦌}
    (hX : b.app _ X = finStarVertex 0) (hY : b.app _ Y = finStarVertex 1)
    {T : fiber q X ⟶ fiber q Y} (hT : IsOperadTensorFunctor b q w T)
    (k : (fiber q X) _⦋1⦌) :
    IsEquivalenceEdge ((loc.functor Y hY).app _ (T.app _ k)) :=
  compat w X Y hY T hT 0 hX Fin.elim0 Fin.elim0 (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) k (fun i => i.elim0)

/-- Degenerate case: `idLocalization`, made of identity functors on the point fibres of
`𝟙 : N(Fin∗) → N(Fin∗)`, is compatible.
Catalogue: ht-def-family-of-localization-functors-compatible-with-an-o-monoida. -/
theorem idLocalization_isCompatible : (idLocalization.{u}).IsCompatible := by
  intro _ _ Y _ _ _ _ _ _ _ _ _ _ _ _
  exact isEquivalenceEdge_of_isTerminal (isTerminalFiberId Y) _

/-- Non-instance: a colocalizing edge must start in `D^⊗`, so an edge starting elsewhere is not
one.
Catalogue: ht-def-colocalizing-morphism-in-the-proof-of-proposition-2-2-1-1. -/
theorem not_isColocalizingEdge_of_not_mem {E : SSet.{u}} {A : E.Subcomplex}
    {w : E _⦋1⦌} (outside : E.δ 1 w ∉ A.obj (op ⦋0⦌)) :
    ¬ IsColocalizingEdge A w := by
  rintro ⟨inside, -⟩
  exact outside inside

/-- Degenerate case: when `C^⊗` is the zero ∞-category and `D^⊗ = C^⊗`, all edges are
colocalizing.
Catalogue: ht-def-colocalizing-morphism-in-the-proof-of-proposition-2-2-1-1. -/
theorem isColocalizingEdge_of_isTerminal {E : SSet.{u}} (hE : IsTerminal E)
    (w : E _⦋1⦌) : IsColocalizingEdge ⊤ w := by
  have triangles := isTerminalIhom Δ[2] hE
  have edges := isTerminalIhom Δ[1] hE
  refine ⟨by simp, fun _ T _ _ _ _ _ _ _ => ?_⟩
  exact ⟨⟨{
    l := (isTerminalPullback _ _ triangles stdSimplex.isTerminalObj₀ edges).from T
    fac_left :=
      (isTerminalPullback _ _ triangles stdSimplex.isTerminalObj₀ edges).hom_ext _ _
    fac_right := edges.hom_ext _ _ }⟩⟩

/-- Non-instance with source in `D`: take `D = ⊤` in `Δ[1]`. The edge `0 → 1` is not colocalizing,
since `Map(1, 0)` is empty: lifting in the square on `∅ → Δ⁰` whose bottom map is the identity at
`1` would produce a 2-simplex `(1, 0, 1)`.
Catalogue: ht-def-colocalizing-morphism-in-the-proof-of-proposition-2-2-1-1. -/
theorem not_isColocalizingEdge_top : ¬ IsColocalizingEdge
    (⊤ : (Δ[1] : SSet.{u}).Subcomplex) (SSet.yonedaEquiv (𝟙 Δ[1])) := by
  rintro ⟨-, lifting⟩
  let bottom : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj Δ[1] :=
    curry (const (vtx 1))
  refine absurd (lifting (Subcomplex.ι ⊥) (Subcomplex.isInitialBot.to _) bottom ?_
    (fun _ => by simp) ⟨Subcomplex.isInitialBot.hom_ext _ _⟩) ?_
  · -- the bottom map ends at the target of the edge
    apply uncurry_injective
    rw [← SSet.yonedaEquiv_comp, curry_pre_app, curry_pre_app,
      uncurry_const, uncurry_curry, Equiv.symm_apply_apply,
      Category.comp_id, SSet.comp_const]
    apply hom_ext_stdSimplex
    rintro ⟨y, z⟩
    change _ = (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ y
    exact (const_app_zero _ _).trans (stdSimplex_δ_zero_app y).symm
  · -- a lift would give a map `Δ[2] ⟶ Δ[1]` that is not monotone on vertices
    rintro ⟨⟨filler⟩⟩
    let H := uncurry (filler.l ≫ pullback.fst _ _)
    have face₁ : (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ▷ Δ[0] ≫ H = const (vtx 1) := by
      have lower := congrArg uncurry filler.fac_right
      simp only [edgeFatSlice.restrict] at lower
      erw [← Category.assoc, uncurry_pre_app] at lower
      exact lower.trans (uncurry_curry _)
    have face₀ : (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ▷ Δ[0] ≫ H =
        Δ[1] ◁ stdSimplex.isTerminalObj₀.from _ ≫ fst _ _ ≫
          SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 Δ[1])) := by
      have glued := congrArg uncurry (filler.l ≫= pullback.condition)
      erw [← Category.assoc, uncurry_pre_app, ← Category.assoc, SSet.comp_const] at glued
      rw [uncurry_const] at glued
      exact glued
    have corner₀ : (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]).app _ (vtx 0) = vtx 0 :=
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
    have corner₁ : (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]).app _ (vtx 0) = vtx 1 :=
      SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
    let κ : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ H
    have κ₀ : κ.app _ (vtx 0) = vtx 1 := by
      have value := congrArg (fun ψ => ψ.app _ (vtx 0, vtx 0)) face₁
      change H.app _ ((stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]).app _ (vtx 0), vtx 0) = _ at value
      change H.app _ (vtx 0, (stdSimplex.isTerminalObj₀.from _).app _ (vtx 0)) = _
      rw [stdSimplex_zero_eq
        ((stdSimplex.isTerminalObj₀.from _).app _ (vtx 0)), ← corner₀]
      exact value.trans (const_app_zero _ _)
    have κ₁ : κ.app _ (vtx 1) = vtx 0 := by
      have value := congrArg (fun ψ => ψ.app _ (vtx 0, vtx 0)) face₀
      change H.app _ ((stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]).app _ (vtx 0), vtx 0) =
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 Δ[1]))).app _ (vtx 0) at value
      rw [Equiv.symm_apply_apply, corner₁] at value
      change H.app _ (vtx 1, (stdSimplex.isTerminalObj₀.from _).app _ (vtx 1)) = _
      rw [stdSimplex_zero_eq
        ((stdSimplex.isTerminalObj₀.from _).app _ (vtx 1))]
      exact value
    have order := stdSimplex_le_of_hom (k := 2) (m := 1) κ (show (0 : Fin 3) ≤ 1 by decide)
    rw [κ₀, κ₁] at order
    exact absurd order (by decide)

/-- Positive instance outside the terminal case: the degenerate edge at the vertex `1` of `Δ[1]` is
colocalizing for `D = ⊤`. Here `ψ` identifies the fat slice with the edges that end at `1`, its
inverse being `(a → 1) ↦ (a, 1, 1)`. With the fat slice taken along the face `{0, 2}` instead, the
statement, as we formalise it, fails in Lean.
Catalogue: ht-def-colocalizing-morphism-in-the-proof-of-proposition-2-2-1-1. -/
theorem isColocalizingEdge_σ_one : IsColocalizingEdge
    (⊤ : (Δ[1] : SSet.{u}).Subcomplex) ((Δ[1] : SSet.{u}).σ 0 (vtx 1)) := by
  refine ⟨by simp, fun A B i _ s t ht _ sq => ?_⟩
  -- The edge in question is the constant map at `1`.
  have hconst : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).σ 0 (vtx 1)) = const (vtx 1) :=
    yonedaEquiv_symm_σ _
  -- Endomorphisms of `Δ[1]` are determined by their two values on vertices.
  have vertexwise : ∀ φ ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1],
      φ.app _ (vtx 0) = ψ.app _ (vtx 0) → φ.app _ (vtx 1) = ψ.app _ (vtx 1) → φ = ψ := by
    intro φ ψ h0 h1
    have agree : ∀ c : Fin 2, φ.app _ (vtx c) = ψ.app _ (vtx c) := by
      intro c
      fin_cases c
      exacts [h0, h1]
    apply hom_ext_stdSimplex
    intro y
    rw [stdSimplex_vtx_eq y]
    exact agree (stdSimplex.obj₀Equiv y)
  -- The degeneracy `(a, b) ↦ (a, b, b)` and its two relevant faces.
  let deg : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 1
  have face_zero : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ deg
      = stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 0 := by
    apply vertexwise <;> exact SSet.stdSimplex.ext _ _ fun m => by fin_cases m; rfl
  have face_one : (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ deg = 𝟙 _ := by
    apply vertexwise <;> exact SSet.stdSimplex.ext _ _ fun m => by fin_cases m; rfl
  -- The edges classified by `t` all end at `1`.
  have t_end : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ B ≫ uncurry t =
      const (vtx 1) := by
    have key := congrArg uncurry ht
    rw [uncurry_pre_app, ← SSet.yonedaEquiv_comp, curry_pre_app, uncurry_const, hconst] at key
    simpa only [SSet.comp_const] using key
  have glue : curry (deg ▷ B ≫ uncurry t) ≫ (pre (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2])).app Δ[1] =
      stdSimplex.isTerminalObj₀.from B ≫ const (SSet.yonedaEquiv
        (curry (fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm
          ((Δ[1] : SSet.{u}).σ 0 (vtx 1))))) := by
    apply uncurry_injective
    rw [curry_pre_app, uncurry_curry, SSet.comp_const, uncurry_const, hconst]
    simp only [SSet.comp_const]
    rw [← comp_whiskerRight_assoc, face_zero, comp_whiskerRight_assoc, t_end, SSet.comp_const]
  let d : B ⟶ edgeFatSlice ((Δ[1] : SSet.{u}).σ 0 (vtx 1)) :=
    pullback.lift (curry (deg ▷ B ≫ uncurry t)) (stdSimplex.isTerminalObj₀.from B) glue
  refine ⟨⟨{ l := d, fac_left := ?_, fac_right := ?_ }⟩⟩
  · -- Upper triangle: a 2-simplex whose last edge is constant is degenerate.
    let G := uncurry (s ≫ pullback.fst _ _)
    have G_zero : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ▷ A ≫ G = const (vtx 1) := by
      have key := congrArg uncurry (s ≫= pullback.condition)
      erw [← Category.assoc, uncurry_pre_app, ← Category.assoc, SSet.comp_const] at key
      rw [uncurry_const] at key
      exact key.trans (by rw [hconst]; simp only [SSet.comp_const])
    have G_one : (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ▷ A ≫ G =
        Δ[1] ◁ i ≫ uncurry t := by
      have key := congrArg uncurry sq.w
      change uncurry (s ≫ pullback.fst _ _ ≫ (pre (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2])).app Δ[1]) =
        _ at key
      erw [← Category.assoc, uncurry_pre_app, uncurry_natural_left] at key
      exact key
    have G_last : ∀ (y : (Δ[1] : SSet.{u}) _⦋0⦌) (k : A _⦋0⦌),
        G.app _ ((stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _ y, k) = vtx 1 :=
      fun y k => (congrArg (fun φ => φ.app _ (y, k)) G_zero).trans (const_app_zero _ _)
    have G_congr : ∀ (z w : (Δ[2] : SSet.{u}) _⦋0⦌) (k : A _⦋0⦌), z = w →
        G.app _ (z, k) = G.app _ (w, k) := by
      intro z w k hzw
      rw [hzw]
    -- The composite `Δ[2] ⟶ Δ[1] ⟶ Δ[2]` fixes `0` and `2` and sends `1` to `2`.
    have r0 : (deg ≫ (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2])).app _ (vtx 0) = vtx 0 :=
      SSet.stdSimplex.ext _ _ fun m => by fin_cases m; rfl
    have r1 : (deg ≫ (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2])).app _ (vtx 1) =
        (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _ (vtx 1) :=
      SSet.stdSimplex.ext _ _ fun m => by fin_cases m; rfl
    have r2 : (deg ≫ (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2])).app _ (vtx 2) = vtx 2 :=
      SSet.stdSimplex.ext _ _ fun m => by fin_cases m; rfl
    have mid : (vtx 1 : (Δ[2] : SSet.{u}) _⦋0⦌) =
        (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _ (vtx 0) :=
      SSet.stdSimplex.ext _ _ fun m => by fin_cases m; rfl
    -- Hence `G` does not see the difference between that composite and the identity.
    have G_fixed : ∀ (c : Fin 3) (k : A _⦋0⦌),
        G.app _ ((deg ≫ (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2])).app _ (vtx c), k) =
          G.app _ (vtx c, k) := by
      intro c k
      fin_cases c
      · exact G_congr _ _ k r0
      · exact ((G_congr _ _ k r1).trans (G_last (vtx 1) k)).trans
          ((G_congr _ _ k mid).trans (G_last (vtx 0) k)).symm
      · exact G_congr _ _ k r2
    apply pullback.hom_ext
    · apply uncurry_injective
      erw [Category.assoc]
      erw [pullback.lift_fst]
      rw [uncurry_natural_left, uncurry_curry, whisker_exchange_assoc, ← G_one,
        ← comp_whiskerRight_assoc]
      apply hom_ext_stdSimplex
      rintro ⟨x, k⟩
      change G.app _ ((deg ≫ stdSimplex.δ 1).app _ x, k) = G.app _ (x, k)
      rw [stdSimplex_vtx_eq x]
      exact G_fixed (stdSimplex.obj₀Equiv x) k
    · exact IsTerminal.hom_ext stdSimplex.isTerminalObj₀ _ _
  · -- Lower triangle: restricting the degenerate 2-simplex along `{0, 2}` returns the edge.
    apply uncurry_injective
    change uncurry (d ≫ pullback.fst _ _ ≫ (pre (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2])).app Δ[1]) = _
    erw [pullback.lift_fst_assoc]
    rw [curry_pre_app, uncurry_curry, ← comp_whiskerRight_assoc, face_one, id_whiskerRight,
      Category.id_comp]

end OperadLocalizationSanity
