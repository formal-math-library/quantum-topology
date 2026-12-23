import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-- `Hom([0], [1])` has exactly two elements and `[0]` has only the identity endomorphism. -/
theorem simplexCategory_hom_zero_one :
    Nonempty ((⦋0⦌ ⟶ ⦋1⦌) ≃ Fin 2) ∧ Subsingleton (⦋0⦌ ⟶ ⦋0⦌) :=
  ⟨⟨{ toFun := fun f => f.toOrderHom 0
      invFun := fun i => SimplexCategory.const _ _ i
      left_inv := fun f => (SimplexCategory.eq_const_of_zero f).symm
      right_inv := fun _ => rfl }⟩,
    ⟨fun f g => by rw [SimplexCategory.eq_const_to_zero f, SimplexCategory.eq_const_to_zero g]⟩⟩

/-- The map from a simplicial set to the terminal object is a Kan fibration iff the simplicial set
is a Kan complex. -/
theorem kanFibration_terminal_from_iff (X : SSet.{u}) :
    SSet.modelCategoryQuillen.J.rlp (terminal.from X) ↔ SSet.KanComplex X :=
  (SSet.modelCategoryQuillen.fibration_iff _).symm

/-- A simplicial set admits a basepoint iff it has a `0`-simplex; the empty simplicial set is not
pointed. -/
theorem pointedSSet_exists_iff (X : SSet.{u}) :
    (∃ P : PointedSSet.{u}, P.right = X) ↔ Nonempty (X _⦋0⦌) := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨SSet.unitHomEquiv _ P.hom⟩
  · rintro ⟨x⟩
    exact ⟨Under.mk ((SSet.unitHomEquiv X).symm x), rfl⟩

/-- A map of pointed simplicial sets sends the basepoint to the basepoint. -/
theorem pointedSSet_hom_basepoint {P Q : PointedSSet.{u}} (f : P ⟶ Q) :
    f.right.app _ (SSet.unitHomEquiv _ P.hom) = SSet.unitHomEquiv _ Q.hom := by
  rw [← Under.w f]
  rfl

/-- The basepoint of a pointed `G`-simplicial set is a `G`-invariant `0`-simplex. -/
theorem pointedGSSet_basepoint_invariant {G : Type u} [Group G] (P : PointedGSSet.{u} G) :
    ∃ x : P.right.V _⦋0⦌, ∀ g : G, (P.right.ρ g : P.right.V ⟶ P.right.V).app _ x = x := by
  refine ⟨P.hom.hom.app _ PUnit.unit, fun g => ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (P.hom.comm g) (op ⦋0⦌)) PUnit.unit
  simpa only [Action.tensorUnit_V, Monoidal.tensorUnit_obj, NatTrans.comp_app, comp_apply,
    Action.tensorUnit_ρ, Category.id_comp] using h.symm

/-- For the trivial group every `0`-simplex `x` of a `G`-simplicial set `X` is a basepoint: there
is a pointed `G`-simplicial set `(X, x)`, as for plain simplicial sets. -/
theorem pointedGSSet_trivialGroup (X : Action SSet.{u} PUnit.{u + 1}) (x : X.V _⦋0⦌) :
    ∃ b : 𝟙_ (Action SSet.{u} PUnit.{u + 1}) ⟶ X,
      (PointedGSSet.toPointedSSet (Under.mk b : PointedGSSet.{u} PUnit.{u + 1})).hom =
        (SSet.unitHomEquiv X.V).symm x :=
  ⟨⟨(SSet.unitHomEquiv X.V).symm x, fun g => by
      obtain rfl : g = 1 := Subsingleton.elim _ _
      simp only [map_one, End.one_def, Category.id_comp, Category.comp_id]⟩, rfl⟩

/-- A pointed `G`-simplicial set with its action replaced by the trivial one. -/
def trivialized {G : Type u} [Group G] (X : PointedGSSet.{u} G) : PointedGSSet.{u} G :=
  Under.mk (Y := Action.trivial G X.right.V)
    ⟨X.hom.hom, fun _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- `Map_{S∗}(∗, Y)` is a point in every degree: the only pointed map out of the point is
constant. -/
theorem mappingSpace_point_subsingleton (Y : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((PointedSSet.mappingSpace (Under.mk (𝟙 (𝟙_ SSet.{u}))) Y).right.obj n) := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  apply Subtype.ext
  change 𝟙 (𝟙_ SSet.{u}) ▷ _ ≫ a = toUnit _ ≫ Y.hom at ha
  change 𝟙 (𝟙_ SSet.{u}) ▷ _ ≫ b = toUnit _ ≫ Y.hom at hb
  rw [id_whiskerRight, Category.id_comp] at ha hb
  exact ha.trans hb.symm

/-- For the trivial group every pointed map is equivariant: `Map_G(X, Y) = Map_{S∗}(X, Y)`. -/
theorem equivariantMappingSpace_trivialGroup (X Y : PointedGSSet.{u} PUnit.{u + 1}) :
    PointedSSet.equivariantMappingSpace X Y = ⊤ := by
  ext n f
  refine ⟨fun _ => by simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ],
    fun _ g => ?_⟩
  obtain rfl : g = 1 := Subsingleton.elim _ _
  simp only [map_one, End.one_def, id_whiskerRight, Category.id_comp]
  exact (Category.comp_id _).symm

/-- The projection `X × Δ[n] → X` is an `n`-simplex of `Map_G(X, X)`. -/
theorem equivariantMappingSpace_fst_mem {G : Type u} [Group G] (X : PointedGSSet.{u} G)
    (n : SimplexCategoryᵒᵖ) :
    ∃ f ∈ (PointedSSet.equivariantMappingSpace X X).obj n,
      (f.1 : X.right.V ⊗ SSet.stdSimplex.obj n.unop ⟶ X.right.V) = fst _ _ := by
  refine ⟨⟨fst _ _, ?_⟩, fun g => ?_, rfl⟩
  · change X.hom.hom ▷ _ ≫ fst _ _ = toUnit _ ≫ X.hom.hom
    rw [whiskerRight_fst]
    exact congrArg (· ≫ X.hom.hom) (toUnit_unique _ _)
  · exact whiskerRight_fst _ _

/-- If `g` acts nontrivially on `X`, the projection `X × Δ[0] → X` is not a `0`-simplex of
`Map_G(X, X_triv)`: it is pointed but not equivariant. -/
theorem equivariantMappingSpace_fst_not_mem {G : Type u} [Group G] (X : PointedGSSet.{u} G)
    (g : G) (hg : (X.right.ρ g : X.right.V ⟶ X.right.V) ≠ 𝟙 _) :
    ∀ f ∈ (PointedSSet.equivariantMappingSpace X (trivialized X)).obj (op ⦋0⦌),
      (f.1 : X.right.V ⊗ Δ[0] ⟶ X.right.V) ≠ fst _ _ := by
  intro f hf hfst
  apply hg
  have h := hf g
  rw [hfst] at h
  have h2 := (whiskerRight_fst (X.right.ρ g : X.right.V ⟶ X.right.V) Δ[0]).symm.trans h
  have h3 := lift (𝟙 X.right.V) (toUnit _ ≫ SSet.stdSimplex.isTerminalObj₀.from _) ≫= h2
  simp only [lift_fst_assoc, Category.id_comp] at h3
  exact h3

/-- Every simplex of `S¹` comes from `Δ[1]` or from the point. -/
theorem circle_cases (k : SimplexCategoryᵒᵖ) (z : PointedSSet.circle.{u}.right.obj k) :
    (∃ x, (pushout.inl (SSet.boundary.{u} 1).ι (toUnit _)).app k x = z) ∨
      ∃ x, (pushout.inr (SSet.boundary.{u} 1).ι (toUnit _)).app k x = z := by
  obtain ⟨x, hx⟩ | ⟨x, hx⟩ := Types.eq_or_eq_of_isPushout (IsPushout.of_hasPushout _ _)
    ((pushoutObjIso (SSet.boundary.{u} 1).ι (toUnit _) k).hom z)
  · refine Or.inl ⟨x, ?_⟩
    exact (ConcreteCategory.congr_hom (inl_comp_pushoutObjIso_inv (SSet.boundary.{u} 1).ι
      (toUnit (SSet.boundary.{u} 1 : SSet.{u})) k) x).symm.trans
      ((congrArg (pushoutObjIso (SSet.boundary.{u} 1).ι (toUnit _) k).inv hx).trans
        (ConcreteCategory.congr_hom
          (pushoutObjIso (SSet.boundary.{u} 1).ι (toUnit _) k).hom_inv_id z))
  · refine Or.inr ⟨x, ?_⟩
    exact (ConcreteCategory.congr_hom (inr_comp_pushoutObjIso_inv (SSet.boundary.{u} 1).ι
      (toUnit (SSet.boundary.{u} 1 : SSet.{u})) k) x).symm.trans
      ((congrArg (pushoutObjIso (SSet.boundary.{u} 1).ι (toUnit _) k).inv hx).trans
        (ConcreteCategory.congr_hom
          (pushoutObjIso (SSet.boundary.{u} 1).ι (toUnit _) k).hom_inv_id z))

/-- `S¹` has exactly one `0`-simplex, the basepoint (its only nondegenerate `0`-simplex). -/
instance circle_subsingleton_zero : Subsingleton (PointedSSet.circle.{u}.right _⦋0⦌) := by
  suffices h : ∀ z, z = (pushout.inr (SSet.boundary.{u} 1).ι (toUnit _)).app _ PUnit.unit from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro z
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := circle_cases _ z
  · have hx : x ∈ (SSet.boundary.{u} 1).obj (op ⦋0⦌) := fun h => by
      obtain ⟨a, ha⟩ := h 0
      obtain ⟨b, hb⟩ := h 1
      rw [Subsingleton.elim (α := Fin 1) a b, hb] at ha
      exact absurd ha (by decide)
    have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pushout.condition (f := (SSet.boundary.{u} 1).ι)
        (g := toUnit _)) (op ⦋0⦌)) ⟨x, hx⟩
    exact e
  · rfl

/-- The image in `S¹` of the nondegenerate `1`-simplex of `Δ[1]` is nondegenerate. -/
theorem circle_generator_nonDegenerate :
    (pushout.inl (SSet.boundary.{u} 1).ι (toUnit _)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ∈
      PointedSSet.circle.{u}.right.nonDegenerate 1 := by
  rintro ⟨m, hm, f, y, hy⟩
  obtain rfl : m = 0 := by omega
  rw [Subsingleton.elim y ((pushout.inr (SSet.boundary.{u} 1).ι (toUnit _)).app _ PUnit.unit)] at hy
  have hy' := (ConcreteCategory.congr_hom
    ((pushout.inr (SSet.boundary.{u} 1).ι (toUnit _)).naturality f.op) PUnit.unit).trans hy
  have hL := ConcreteCategory.congr_hom
    (inl_comp_pushoutObjIso_hom (SSet.boundary.{u} 1).ι (toUnit _) (op ⦋1⦌))
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hR := ConcreteCategory.congr_hom
    (inr_comp_pushoutObjIso_hom (SSet.boundary.{u} 1).ι (toUnit _) (op ⦋1⦌))
    ((𝟙_ SSet.{u}).map f.op PUnit.unit)
  have e := hL.symm.trans
    ((congrArg (pushoutObjIso (SSet.boundary.{u} 1).ι (toUnit _) (op ⦋1⦌)).hom hy').symm.trans hR)
  obtain ⟨s, hs, -⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    (pushoutIsPushout ((SSet.boundary.{u} 1).ι.app (op ⦋1⦌))
      ((toUnit (SSet.boundary.{u} 1 : SSet.{u})).app (op ⦋1⦌)))
    (fun a b h => Subtype.ext h) _ _).1 e
  exact s.2 (by rw [show s.1 = _ from hs]; exact fun b => ⟨b, rfl⟩)

/-- In universe `0`, the simplicial set underlying `S¹` is Mathlib's `SSet.S1`, the coequalizer of
`δ 0, δ 1 : Δ[0] ⟶ Δ[1]`: the pushout along `∂Δ[1] → 𝟙_ SSet` is such a coequalizer, because
`∂Δ[1]` is generated by its two vertices. -/
theorem circle_iso_S1 : Nonempty (PointedSSet.circle.{0}.right ≅ SSet.S1) := by
  let e : 𝟙_ SSet.{0} ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hι : ∀ i : Fin 2, SSet.boundary.ι i ≫ toUnit (∂Δ[1] : SSet.{0}) ≫ e = 𝟙 _ :=
    fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc : SSet.stdSimplex.δ 0 ≫ pushout.inl ∂Δ[1].ι (toUnit (∂Δ[1] : SSet.{0})) =
      SSet.stdSimplex.δ 1 ≫ pushout.inl ∂Δ[1].ι (toUnit (∂Δ[1] : SSet.{0})) := by
    rw [← SSet.boundary.ι_ι, ← SSet.boundary.ι_ι, Category.assoc, Category.assoc,
      pushout.condition, ← Category.assoc, ← Category.assoc,
      toUnit_unique (SSet.boundary.ι 0 ≫ toUnit _) (SSet.boundary.ι 1 ≫ toUnit _)]
  refine ⟨IsColimit.coconePointUniqueUpToIso (s := Cofork.ofπ _ hc) ?_ (colimit.isColimit _)⟩
  refine Cofork.IsColimit.mk _
    (fun s => pushout.desc s.π (e ≫ SSet.stdSimplex.δ 0 ≫ s.π) ?_)
    (fun s => pushout.inl_desc _ _ _) (fun s m hm => pushout.hom_ext ?_ ?_)
  · refine SSet.boundary.hom_ext fun i => ?_
    rw [SSet.boundary.ι_ι_assoc, ← Category.assoc, ← Category.assoc, Category.assoc _ _ e, hι,
      Category.id_comp]
    fin_cases i
    · rfl
    · exact s.condition.symm
  · exact hm.trans (pushout.inl_desc _ _ _).symm
  · have hm' : pushout.inl ∂Δ[1].ι (toUnit (∂Δ[1] : SSet.{0})) ≫ m = s.π := hm
    have h1 : e ≫ SSet.boundary.ι 0 ≫ toUnit _ = 𝟙 (𝟙_ SSet.{0}) := toUnit_unique _ _
    rw [pushout.inr_desc, ← hm', ← SSet.boundary.ι_ι_assoc (n := 0), pushout.condition_assoc,
      reassoc_of% h1]

/-- `π₀(L, L; v)` is a point. -/
theorem relHomotopySet_top_zero (L : SSet.{u}) (v : ((⊤ : L.Subcomplex) : SSet.{u}) _⦋0⦌) :
    Subsingleton (SSet.relHomotopySet (⊤ : L.Subcomplex) v 0).X := by
  have key : ∀ a : SSet.π₀ L, ∃ k : SSet.π₀ ((⊤ : L.Subcomplex) : SSet.{u}),
      SSet.mapπ₀ (⊤ : L.Subcomplex).ι k = a := fun a => by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    exact ⟨SSet.π₀.mk ⟨x, by simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ]⟩,
      SSet.mapπ₀_mk _ _⟩
  change Subsingleton (Quot _)
  refine ⟨fun a b => Quot.inductionOn a fun a => Quot.inductionOn b fun b => Quot.sound ?_⟩
  obtain ⟨k, hk⟩ := key a
  obtain ⟨k', hk'⟩ := key b
  exact ⟨k, k', hk, hk'⟩

/-- The component of any vertex of `K` is the null element of `π₀(L, K; v)`. -/
theorem relHomotopySet_zero_vertex {L : SSet.{u}} (K : L.Subcomplex) (v k : (K : SSet.{u}) _⦋0⦌) :
    (Quot.mk _ (SSet.π₀.mk (K.ι.app _ k)) : (SSet.relHomotopySet K v 0).X) =
      (SSet.relHomotopySet K v 0).point :=
  Quot.sound ⟨SSet.π₀.mk k, SSet.π₀.mk v, SSet.mapπ₀_mk _ _, SSet.mapπ₀_mk _ _⟩

/-- The vertex `i` of `∂Δ[1]`. -/
def boundaryOneVertex (i : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm i, by rw [SSet.boundary_obj_eq_univ 0 1]; trivial⟩

/-- `π₀(∂Δ[1], K; 0)` for `K` the subcomplex of the vertex `0` is not a point: the component of the
vertex `1` does not meet `K`. -/
theorem relHomotopySet_zero_boundary_nontrivial :
    Nontrivial (SSet.relHomotopySet (SSet.Subcomplex.ofSimplex (boundaryOneVertex.{u} 0))
      ⟨boundaryOneVertex 0, SSet.Subcomplex.mem_ofSimplex_obj _⟩ 0).X := by
  let K := SSet.Subcomplex.ofSimplex (boundaryOneVertex.{u} 0)
  let Ψ : SSet.π₀ (∂Δ[1] : SSet.{u}) → Fin 2 := SSet.π₀.lift (fun x => x.1 0) fun x₀ x₁ e => by
    refine (congrArg (fun x => x.1 0) e.src_eq).symm.trans
      (Eq.trans ?_ (congrArg (fun x => x.1 0) e.tgt_eq))
    change e.edge.1 0 = e.edge.1 1
    by_contra h
    refine e.edge.2 fun j => ?_
    have hm : e.edge.1 0 ≤ e.edge.1 1 := SSet.stdSimplex.monotone_apply e.edge.1 (by decide)
    have key : ∀ a b : Fin 2, a ≠ b → a ≤ b → a = 0 ∧ b = 1 := by decide
    obtain ⟨h0, h1⟩ := key _ _ h hm
    by_cases hj : j = 0
    · exact ⟨0, show e.edge.1 0 = j from h0.trans hj.symm⟩
    · exact ⟨1, show e.edge.1 1 = j from h1.trans ((by decide : ∀ j : Fin 2, j ≠ 0 → 1 = j) j hj)⟩
  have hK : ∀ k : SSet.π₀ (K : SSet.{u}), Ψ (SSet.mapπ₀ K.ι k) = 0 := by
    intro k
    induction k using SSet.π₀.rec with
    | mk y =>
      obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 y.2
      change y.1.1 0 = 0
      rw [← hf]
      rfl
  let Φ : (SSet.relHomotopySet K ⟨boundaryOneVertex 0, SSet.Subcomplex.mem_ofSimplex_obj _⟩ 0).X →
      Fin 2 :=
    Quot.lift Ψ (by rintro a b ⟨k, k', rfl, rfl⟩; rw [hK, hK])
  refine ⟨Quot.mk _ (SSet.π₀.mk (boundaryOneVertex 1)),
    Quot.mk _ (SSet.π₀.mk (boundaryOneVertex 0)), fun h => ?_⟩
  have h' : (1 : Fin 2) = 0 := congrArg Φ h
  exact absurd h' (by decide)

/-- `πₙ₊₁(L, L; v)` is a point: a map of triples deforms to the constant map by pushing the last
cube coordinate to `1`. -/
theorem relHomotopySet_top_succ (L : SSet.{u}) (v : ((⊤ : L.Subcomplex) : SSet.{u}) _⦋0⦌)
    (n : ℕ) : Subsingleton (SSet.relHomotopySet (⊤ : L.Subcomplex) v (n + 1)).X := by
  have hsurj : Function.Surjective (SSet.toTop.map (⊤ : L.Subcomplex).ι).hom := fun p =>
    ⟨(TopCat.homeoOfIso (SSet.toTop.mapIso (SSet.Subcomplex.topIso L))).symm p,
      (TopCat.homeoOfIso (SSet.toTop.mapIso (SSet.Subcomplex.topIso L))).apply_symm_apply p⟩
  let c : {f : C(Fin (n + 1) → unitInterval, |L|) // SSet.IsRelCubeMap ⊤ v n f} :=
    ⟨ContinuousMap.const _ (SSet.relBasepoint ⊤ v), fun _ _ => ⟨_, rfl⟩, fun _ _ => rfl⟩
  let push : C(unitInterval × (Fin (n + 1) → unitInterval), Fin (n + 1) → unitInterval) :=
    ⟨fun p => Function.update p.2 (Fin.last n) (max p.1 (p.2 (Fin.last n))),
      continuous_snd.update _ (continuous_fst.max ((continuous_apply _).comp continuous_snd))⟩
  have h : ∀ f : {f : C(Fin (n + 1) → unitInterval, |L|) // SSet.IsRelCubeMap ⊤ v n f},
      Nonempty (ContinuousMap.HomotopyWith f.1 c.1 (SSet.IsRelCubeMap ⊤ v n)) := by
    rintro ⟨f, -, hJ⟩
    have hJ' : ∀ (t : unitInterval) (y : Fin (n + 1) → unitInterval),
        (y (Fin.last n) = 1 ∨ ∃ i ≠ Fin.last n, y i = 0 ∨ y i = 1) →
          f (push (t, y)) = SSet.relBasepoint ⊤ v := by
      rintro t y (hy | ⟨i, hi, hy⟩)
      · refine hJ _ (Or.inl ?_)
        show Function.update y (Fin.last n) (max t (y (Fin.last n))) (Fin.last n) = 1
        rw [Function.update_self, hy, max_eq_right unitInterval.le_one']
      · refine hJ _ (Or.inr ⟨i, hi, ?_⟩)
        rw [show push (t, y) i = y i from Function.update_of_ne hi _ _]
        exact hy
    refine ⟨{ toFun := fun p => f (push p),
              continuous_toFun := f.continuous.comp push.continuous,
              map_zero_left := fun y => ?_,
              map_one_left := fun y => hJ _ (Or.inl ?_),
              prop' := fun t => ⟨fun _ _ => hsurj _, fun y hy => hJ' t y hy⟩ }⟩
    · show f (Function.update y (Fin.last n) (max 0 (y (Fin.last n)))) = f y
      rw [max_eq_right unitInterval.nonneg', Function.update_eq_self]
    · show Function.update y (Fin.last n) (max 1 (y (Fin.last n))) (Fin.last n) = 1
      rw [Function.update_self, max_eq_left unitInterval.le_one']
  change Subsingleton (Quot _)
  exact ⟨fun a b => Quot.inductionOn a fun f => Quot.inductionOn b fun g =>
    (Quot.sound (a := f) (b := c) (h f)).trans (Quot.sound (a := g) (b := c) (h g)).symm⟩

