import Canon.AlgebraicGeometry.Spectral.AffineLine

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)" => nerve (AsSmall.{u} FinBasedSet.Skel)
set_option hygiene false in
local notation "N(Fin∗)ᵒᵖ" => nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ

namespace SSet

/-- Evaluating the transpose of `g : K × Y ⟶ X` at a vertex `k` of `K`. -/
theorem curry_comp_evalAt {K X Y : SSet.{u}} (g : K ⊗ Y ⟶ X) (k : K _⦋0⦌) :
    curry g ≫ evalAt X k = lift (const k) (𝟙 Y) ≫ g := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const k) (curry g) = lift (const k) (𝟙 Y) ≫ (K ◁ curry g) by
      rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app]

/-- The identity edge of `x`, a point of `Q_{x/}`. -/
def idPoint (Q : SSet.{u}) (x : Q _⦋0⦌) : Δ[0] ⟶ underSpace Q x :=
  pullback.lift (curry (const x)) (𝟙 _) (by rw [curry_comp_evalAt, comp_const, Category.id_comp])

/-- The identity edge of `x` lies over `x`: `id_x ∈ Map(x, x)`. -/
theorem idPoint_corepresented (Q : SSet.{u}) (x : Q _⦋0⦌) :
    idPoint Q x ≫ corepresented Q x = const x := by
  rw [idPoint, corepresented, pullback.lift_fst_assoc, curry_comp_evalAt, comp_const]

/-- Test (variance): for the walking arrow `0 → 1`, `Map(0, -)` has a point over `1`. -/
theorem corepresented_stdSimplex_one :
    ∃ s : Δ[0] ⟶ underSpace (Δ[1] : SSet.{0}) (stdSimplex.obj₀Equiv.symm 0),
      s ≫ corepresented _ (stdSimplex.obj₀Equiv.symm 0) = const (stdSimplex.obj₀Equiv.symm 1) :=
  ⟨pullback.lift (curry (fst Δ[1] Δ[0])) (𝟙 _)
      (by rw [curry_comp_evalAt, lift_fst, Category.id_comp]),
    by rw [corepresented, pullback.lift_fst_assoc, curry_comp_evalAt, lift_fst]⟩

/-- Vertex values of a map `Δ[1] ⟶ Δ[1]` are the values of its simplex. -/
theorem vertex_app (φ : (Δ[1] : SSet.{0}) ⟶ Δ[1]) (i : Fin 2) :
    φ.app _ (stdSimplex.obj₀Equiv.symm i) = stdSimplex.obj₀Equiv.symm (yonedaEquiv φ i) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply φ]
  ext j
  fin_cases j
  rfl

/-- Non-instance (variance and basepoint): for the walking arrow `0 → 1`, `Map(1, -)` has no
point over `0`. It fails for the basepoint-free `Q^{Δ¹}`, whose fibre over `0` holds `id_0`. -/
theorem not_corepresented_stdSimplex_one_zero :
    ¬ ∃ s : Δ[0] ⟶ underSpace (Δ[1] : SSet.{0}) (stdSimplex.obj₀Equiv.symm 1),
      s ≫ corepresented _ (stdSimplex.obj₀Equiv.symm 1) =
        const (stdSimplex.obj₀Equiv.symm 0) := by
  rintro ⟨s, hs⟩
  set g := uncurry (s ≫ pullback.fst _ _) with hg
  have hp : s ≫ pullback.fst _ _ = curry g := (curry_uncurry _).symm
  have h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[0]) ≫ g =
      const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← curry_comp_evalAt, ← hp, Category.assoc, pullback.condition, ← Category.assoc,
      comp_const]
  have h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[0]) ≫ g =
      const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← curry_comp_evalAt, ← hp, Category.assoc]
    exact hs
  let φ : (Δ[1] : SSet.{0}) ⟶ Δ[1] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ g
  have hφ : ∀ (i : Fin 2) (j : Fin 2), lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[0]) ≫ g =
      const (stdSimplex.obj₀Equiv.symm j) → yonedaEquiv φ i = j := by
    intro i j h
    have := congrArg (fun f => yonedaEquiv f) h
    have e : lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[0]) =
        const (stdSimplex.obj₀Equiv.symm i) ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) := by
      rw [comp_lift, Category.comp_id]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e, Category.assoc] at this
    simp only [yonedaEquiv_comp, yonedaEquiv_const] at this
    rw [vertex_app] at this
    exact stdSimplex.obj₀Equiv.symm.injective this
  have a := hφ 0 1 h0
  have b := hφ 1 0 h1
  have := stdSimplex.monotone_apply (yonedaEquiv φ) (show (0 : Fin 2) ≤ 1 by decide)
  simp only [a, b] at this
  exact absurd this (by decide)

variable {E : SSet.{u}} (r : E ⟶ N(Fin∗) ⊗ N(Fin∗)ᵒᵖ)

/-- Universal element: `Spec_C(A)(A)` contains `id_A`. -/
theorem spec_universalPoint (A : (commAlgebras r) _⦋0⦌) :
    ∃ s : Δ[0] ⟶ underSpace (commAlgebras r) A, s ≫ spec r A = const A :=
  ⟨idPoint _ A, idPoint_corepresented _ A⟩

/-- Non-instance: the empty `CMon`-valued functor on `Δ⁰` is not corepresentable. -/
theorem not_isCorepresentable_empty :
    ¬ IsCorepresentable
      (⊥ : ((Δ[0] : SSet.{0}) ⊗ nerve (AsSmall.{0} FinBasedSet.Skel)).Subcomplex).ι := by
  rintro ⟨A, f, -, g, -, -, -⟩
  have h := (yonedaEquiv (idPoint _ A ≫ g ≫ pullback.fst _ _)).2
  simp only [Monoidal.tensorObj_obj, Subfunctor.bot_obj] at h
  exact h

/-- A corepresentable functor has a point over its corepresenting object (`id_A`). -/
theorem IsCorepresentable.exists_point {Q T : SSet.{u}} {p : T ⟶ Q ⊗ N(Fin∗)}
    (hp : IsCorepresentable p) :
    ∃ (A : Q _⦋0⦌) (s : Δ[0] ⟶ underlyingSpace p), s ≫ underlyingFunctor p = const A := by
  obtain ⟨A, f, -, g, hg, -⟩ := hp
  exact ⟨A, idPoint _ A ≫ g, by rw [Category.assoc, hg, idPoint_corepresented]⟩

variable (u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a})

/-- Orientation: every edge of `A¹` starts at the unit `1⟨m⟩` (maps `1 → B`, not `B → 1`). -/
theorem affineLine_source :
    (pullback.fst _ _ : affineLineTotal r u ⟶ _) ≫
        evalAt (K := Δ[1]) E (stdSimplex.obj₀Equiv.symm 0) =
      affineLine r u ≫ lift (const u.1) (snd _ _) ≫ commAlgebraEval r := by
  have h : (pullback.fst _ _ : affineLineTotal r u ⟶ _) ≫ _ = pullback.snd _ _ ≫ _ :=
    pullback.condition
  have h' := h =≫ (fst _ _ ≫ fst _ _)
  simp only [Category.assoc, lift_fst, lift_fst_assoc] at h'
  exact h'

/-- The unit point: `A¹(1)⟨m⟩` contains the identity of `1⟨m⟩`, for every `m`. -/
theorem affineLine_unitPoint (m : ℕ) :
    ∃ s : Δ[0] ⟶ affineLineTotal r u,
      s ≫ affineLine r u = lift (const u.1) (const (finPointedVertex m)) := by
  refine ⟨pullback.lift (curry (snd _ _ ≫ lift (const u.1) (const (finPointedVertex m)) ≫
    commAlgebraEval r)) (lift (const u.1) (const (finPointedVertex m))) ?_, pullback.lift_snd _ _ _⟩
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · simp only [Category.assoc, lift_fst, curry_comp_evalAt, lift_snd_assoc]
    simp only [← Category.assoc, comp_lift, comp_const, lift_snd]
  · simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_lift,
      curry_comp_evalAt, lift_snd_assoc, Category.id_comp, lift_fst, lift_snd]
  · simp only [Category.assoc, lift_snd, ← curry_natural_right, ← curry_natural_left]
    simp only [whiskerLeft_snd_assoc, whiskerLeft_snd]

/-- A unit over `⟨1⟩` is invertible: the vertices of `GL₁(R)` are units of `π₀ A¹(R)`. -/
theorem units_isInvertible (x : (affineLineTotal r u) _⦋0⦌)
    (hx : x ∈ (unitsTotal r u).obj (op ⦋0⦌))
    (h1 : (affineLine r u ≫ snd _ _).app _ x = finPointedVertex 1) :
    IsInvertibleVertex (affineLine r u) x := by
  simp only [unitsTotal, fullSubcomplex, Set.mem_ofPred_eq] at hx
  have hx' := hx (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hx'
  refine hx' x (Edge.id x) (N(Fin∗).σ 0 (finPointedVertex 1)) ⟨?_, ?_⟩ ?_ ?_
  · rw [Edge.id_edge, δ_comp_σ_succ'_apply (j := 1) (i := 0) rfl, σ_naturality_apply]
  · rw [Edge.id_edge, σ_naturality_apply, h1]
  · rw [show N(Fin∗).σ 0 (finPointedVertex 1) = finPointedEdge (𝟙 _) from
      congrArg Edge.edge (nerve.edgeMk_id _).symm]
    intro y _
    exact ⟨y, rfl, fun z hz => hz⟩
  · exact δ_comp_σ_self'_apply (j := 0) (i := 0) rfl _

/-- No based map `⟨0⟩ → ⟨1⟩` is inert (`1 ∈ ⟨1⟩` has no preimage). -/
theorem not_isInert_zero_one {m n : FinBasedSet.Skel} (f : m ⟶ n)
    (hm : m = (0 : ℕ)) (hn : n = (1 : ℕ)) : ¬ FinBasedSet.IsInert f := by
  subst hm hn
  intro hf
  obtain ⟨x, hx, -⟩ := hf (some 0) (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])
  rcases x with _ | ⟨⟨_, h⟩⟩
  · exact absurd (hx.symm.trans f.hom.hom.map_point) (by simp only [reduceCtorEq,
      not_false_eq_true])
  · exact absurd h (Nat.not_lt_zero _)

/-- An edge of `N(Fin∗)` from `⟨0⟩` to `⟨1⟩` is not inert. -/
theorem not_isInertEdge_of_zero (φ : N(Fin∗) _⦋1⦌) (h0 : N(Fin∗).δ 1 φ = finPointedVertex 0)
    (h1 : N(Fin∗).δ 0 φ = finPointedVertex 1) : ¬ IsInertEdge φ :=
  not_isInert_zero_one _
    (congrArg (fun v => AsSmall.down.obj (nerveEquiv v)) h0)
    (congrArg (fun v => AsSmall.down.obj (nerveEquiv v)) h1)

/-- Degenerate stage: every vertex of `A¹(R)` over `⟨0⟩` lies in `GL₁(R)` (`GL₁⟨0⟩ = A¹⟨0⟩`). -/
theorem mem_unitsTotal_of_zero (x : (affineLineTotal r u) _⦋0⦌)
    (h0 : (affineLine r u ≫ snd _ _).app _ x = finPointedVertex 0) :
    x ∈ (unitsTotal r u).obj (op ⦋0⦌) := by
  simp only [unitsTotal, fullSubcomplex, Set.mem_ofPred_eq]
  intro f v e φ hφ hin h1
  refine absurd hin (not_isInertEdge_of_zero φ ?_ h1)
  rw [← hφ.2, ← δ_naturality_apply (affineLine r u ≫ snd _ _) (n := 0), e.src_eq,
    Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply, h0]

end SSet

namespace SSet

namespace AffineLineSanity

/-- Every edge is coCartesian for an isomorphism. -/
theorem isCocartesianEdge_of_isIso {X Y : SSet.{u}} (q : X ⟶ Y) [IsIso q] (e : X _⦋1⦌) :
    IsCocartesianEdge q e := fun _ _ τ _ sq =>
  ⟨⟨{ l := τ ≫ inv q
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
      fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- Every edge is Cartesian for an isomorphism. -/
theorem isCartesianEdge_of_isIso {X Y : SSet.{u}} (q : X ⟶ Y) [IsIso q] (e : X _⦋1⦌) :
    IsCartesianEdge q e := fun _ _ τ _ sq =>
  ⟨⟨{ l := τ ≫ inv q
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
      fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- `CAlg(∗)^∨ ⟶ N(Fin∗)ᵒᵖ` is an isomorphism for the terminal presentation. -/
instance isIso_commAlgebraFamilyProj_id :
    IsIso (commAlgebraFamilyProj (𝟙 (N(Fin∗) ⊗ N(Fin∗)ᵒᵖ))) := by
  have : IsIso (commAlgebraFamily (𝟙 (N(Fin∗) ⊗ N(Fin∗)ᵒᵖ))).ι :=
    (Subfunctor.eq_top_iff_isIso _).1 (le_antisymm le_top fun _ _ _ _ _ _ =>
      isCocartesianEdge_of_isIso (𝟙 _) _)
  unfold commAlgebraFamilyProj
  infer_instance

/-- The unique bialgebra object of the terminal symmetric monoidal ∞-category `∗`. -/
def terminalBialgebra : BialgebraObject (𝟙 (N(Fin∗) ⊗ N(Fin∗)ᵒᵖ)) :=
  ⟨inv _, IsIso.inv_hom_id _, fun _ _ => isCartesianEdge_of_isIso _ _⟩

/-- A pullback of terminal simplicial sets over a base on which they agree is terminal. -/
def isTerminalPullback {P R B : SSet.{u}} (f : P ⟶ B) (g : R ⟶ B) (hP : IsTerminal P)
    (hR : IsTerminal R) (h : ∀ {W : SSet.{u}} (a : W ⟶ P) (b : W ⟶ R), a ≫ f = b ≫ g) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun W => pullback.lift (hP.from W) (hR.from W) (h _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hR.hom_ext _ _))

/-- `CAlg(∗)` is terminal. -/
def isTerminalCommAlgebras : IsTerminal (commAlgebras (𝟙 (N(Fin∗) ⊗ N(Fin∗)ᵒᵖ))) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd _ _)).symm

/-- Exponentials of a terminal simplicial set are terminal. -/
def isTerminalIhom {X : SSet.{u}} (hX : IsTerminal X) (K : SSet.{u}) :
    IsTerminal ((ihom K).obj X) :=
  hX.isTerminalObj (ihom K) X

/-- Mapping spaces of a terminal simplicial set are terminal. -/
def isTerminalHomSpace {X : SSet.{u}} (hX : IsTerminal X) (a b : X _⦋0⦌) :
    IsTerminal (homSpace X a b) :=
  isTerminalPullback _ _ (isTerminalIhom hX _) stdSimplex.isTerminalObj₀
    fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hX.hom_ext _ _)

/-- `Q_{x/}` is terminal when `Q` is. -/
def isTerminalUnderSpace {Q : SSet.{u}} (hQ : IsTerminal Q) (x : Q _⦋0⦌) :
    IsTerminal (underSpace Q x) :=
  isTerminalPullback _ _ (isTerminalIhom hQ _) stdSimplex.isTerminalObj₀
    fun _ _ => hQ.hom_ext _ _

/-- Every vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v := fun w =>
  have := isIso_of_isTerminal (isTerminalHomSpace hX v w) isTerminalTensorUnit (toUnit _)
  MorphismProperty.rlp_of_isIso _ _

/-- Over a terminal base, every map between terminal total spaces is an equivalence. -/
theorem isFiberHomotopyEquiv_of_isTerminal {Q T T' : SSet.{u}} (hQ : IsTerminal Q)
    (hT : IsTerminal T) (hT' : IsTerminal T') (π : T ⟶ Q) (π' : T' ⟶ Q) (f : T ⟶ T') :
    IsFiberHomotopyEquiv π π' f :=
  ⟨hQ.hom_ext _ _, hT.from T', hQ.hom_ext _ _,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hT.hom_ext _ _)), hQ.hom_ext _ _⟩,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hT'.hom_ext _ _)), hQ.hom_ext _ _⟩⟩

/-- The unit algebra of `∗`: the vertex of `CAlg(∗)`, which is initial. -/
def terminalUnit : {a : (commAlgebras (𝟙 (N(Fin∗) ⊗ N(Fin∗)ᵒᵖ))) _⦋0⦌ // IsHomInitial _ a} :=
  ⟨yonedaEquiv (isTerminalCommAlgebras.from Δ[0]),
    isHomInitial_of_isTerminal isTerminalCommAlgebras _⟩

/-- Over `C = ∗`, a map into the total space of `A¹` is determined by its image in
`CAlg(∗) × N(Fin∗)` (the edge `1⟨m⟩ → B⟨m⟩` of `C^⊠ = N(Fin∗) × N(Fin∗)ᵒᵖ` is degenerate). -/
theorem affineLineTotal_hom_ext {W : SSet.{u}} (a b : W ⟶ affineLineTotal _ terminalUnit.{u})
    (h : a ≫ affineLine _ terminalUnit.{u} = b ≫ affineLine _ terminalUnit.{u}) : a = b := by
  refine pullback.hom_ext ?_ h
  have hc := (pullback.condition :
    (pullback.fst _ _ : affineLineTotal _ terminalUnit.{u} ⟶ _) ≫ _ = pullback.snd _ _ ≫ _) =≫
      snd _ _
  simp only [Category.assoc, lift_snd] at hc
  have h' : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ := h
  refine (cancel_mono ((ihom Δ[1]).map (𝟙 (N(Fin∗) ⊗ N(Fin∗)ᵒᵖ)))).1 ?_
  rw [Category.assoc, Category.assoc]
  refine ((a ≫= hc).trans ?_).trans (b ≫= hc).symm
  rw [reassoc_of% h']

/-- Over `C = ∗`, `A¹` over `⟨1⟩` is a point. -/
def isTerminalAffineLineUnderlying :
    IsTerminal (underlyingSpace (affineLine _ terminalUnit.{u})) := by
  refine IsTerminal.ofUniqueHom
    (fun W => stdSimplex.isTerminalObj₀.from W ≫
      pullback.lift (affineLine_unitPoint _ terminalUnit.{u} 1).choose (𝟙 Δ[0]) ?_)
    (fun W => ?_)
  · rw [← Category.assoc, (affineLine_unitPoint _ terminalUnit.{u} 1).choose_spec, lift_snd,
      Category.id_comp]
  · have key : ∀ a b : W ⟶ underlyingSpace (affineLine _ terminalUnit.{u}), a = b := by
      intro a b
      have hs : ∀ c : W ⟶ underlyingSpace (affineLine _ terminalUnit.{u}),
          c ≫ pullback.fst _ _ ≫ affineLine _ terminalUnit.{u} ≫ snd _ _ =
            const (finPointedVertex 1) := by
        intro c
        have := c ≫= pullback.condition (f := affineLine _ terminalUnit.{u} ≫ snd _ _)
          (g := const (X := Δ[0]) (finPointedVertex 1))
        simpa only [Category.assoc, comp_const] using this
      refine pullback.hom_ext (affineLineTotal_hom_ext _ _ ?_)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
      refine CartesianMonoidalCategory.hom_ext _ _ (isTerminalCommAlgebras.hom_ext _ _) ?_
      simp only [Category.assoc]
      rw [hs, hs]
    exact fun a => key a _

/-- Degenerate: over the terminal `C = ∗`, `A¹(∗)⟨1⟩` is a point (`Map_∗(1, ∗)` is contractible).
It fails without the `r`-verticality of the edges, which admits one point over each endomorphism
of `(⟨1⟩, ⟨1⟩)` in `N(Fin∗) × N(Fin∗)ᵒᵖ`. -/
theorem affineLine_underlying_isTerminal :
    Nonempty (IsTerminal (underlyingSpace (affineLine _ terminalUnit.{u}))) :=
  ⟨isTerminalAffineLineUnderlying⟩

end AffineLineSanity

end SSet

