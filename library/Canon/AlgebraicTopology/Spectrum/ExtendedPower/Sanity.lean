import Canon.AlgebraicTopology.Spectrum.ExtendedPower

universe w w' u u' v

open CategoryTheory Limits OnePoint

noncomputable section

namespace ExtendedPower.Sanity

section Filtration

variable {𝒞 : Type u} [Category.{v} 𝒞] {D : Diagram 𝒞}

/-- Maps out of `F_s` that agree on every summand `D(n)`, `n ≤ s`, are equal. -/
theorem filtration_hom_ext (F : Filtration D) {s : ℕ∞} {Z : 𝒞} (g g' : F.obj s ⟶ Z)
    (h : ∀ n hn, F.ι s n hn ≫ g = F.ι s n hn ≫ g') : g = g' :=
  Multicofork.IsColimit.hom_ext (F.isColimit s) fun n => h n.1 n.2

/-- The comparison maps compose: `F_s → F_t → F_r` is `F_s → F_r`. -/
theorem filtration_map_comp (F : Filtration D) {s t r : ℕ∞} (h : s ≤ t) (h' : t ≤ r) :
    F.map h ≫ F.map h' = F.map (h.trans h') :=
  filtration_hom_ext F _ _ fun n hn => by
    change (F.cofork s).π ⟨n, hn⟩ ≫ F.map h ≫ F.map h' = (F.cofork s).π ⟨n, hn⟩ ≫ F.map _
    rw [← Category.assoc, F.ι_map]
    exact (F.ι_map h' n (hn.trans h)).trans (F.ι_map (h.trans h') n hn).symm

end Filtration

/-- The explicit `G`-spaces `F_s` of a diagram of `G`-spaces, with the maps `F_s → F_t`, satisfy
the universal property of the natural filtration: each is the multicoequalizer (a colimit
`Multicofork`, in `Action TopCat G`) of the truncated diagram. -/
theorem spaceFiltration_isFiltration {G : Type w} [Monoid G] (D : Diagram (Action TopCat.{u} G)) :
    ∃ F : Filtration D, ∀ s, F.obj s = D.spaceFiltration s := by
  let π : ∀ (s : ℕ∞) (n : (Diagram.multispanShape s).R),
      D.summand n.1 ⟶ D.spaceFiltration s := fun s n =>
    { hom := TopCat.ofHom ⟨fun x => Quot.mk _ ⟨n, x⟩,
        continuous_quot_mk.comp (show Continuous (Sigma.mk
          (β := fun k : {k : ℕ // (k : ℕ∞) ≤ s} => (D.summand k.1).V) n) from
          continuous_sigmaMk)⟩
      comm := fun _ => TopCat.ext fun _ => rfl }
  have w : ∀ (s : ℕ∞) (a : (Diagram.multispanShape s).L),
      (D.multispanIndex s).fst a ≫ π s _ = (D.multispanIndex s).snd a ≫ π s _ :=
    fun s ⟨⟨m, hm⟩, ⟨n, hn⟩, φ⟩ => Action.Hom.ext (TopCat.ext fun z =>
      Quot.sound ⟨m, n, φ, hm, hn, z, rfl, rfl⟩)
  let desc : ∀ (s : ℕ∞) (E : Multicofork (D.multispanIndex s)),
      D.spaceFiltration s ⟶ E.pt := fun s E =>
    { hom := TopCat.ofHom ⟨Quot.lift (fun p => (E.π p.1).hom p.2) (by
          rintro _ _ ⟨m, n, φ, hm, hn, z, rfl, rfl⟩
          exact ConcreteCategory.congr_hom
            (congrArg Action.Hom.hom (E.condition ⟨⟨m, hm⟩, ⟨n, hn⟩, φ⟩)) z),
        continuous_quot_lift _ (continuous_sigma fun n => (E.π n).hom.hom.continuous)⟩
      comm := fun g => TopCat.ext (Quot.ind fun p =>
        ConcreteCategory.congr_hom ((E.π p.1).comm g) p.2) }
  refine ⟨{ cofork := fun s => Multicofork.ofπ _ (D.spaceFiltration s) (π s) (w s)
            isColimit := fun s => Multicofork.IsColimit.mk _ (desc s)
              (fun _ _ => Action.Hom.ext (TopCat.ext fun _ => rfl))
              (fun E m hm => Action.Hom.ext (TopCat.ext (Quot.ind fun p =>
                ConcreteCategory.congr_hom (congrArg Action.Hom.hom (hm p.1)) p.2)))
            map := D.spaceFiltrationMap
            ι_map := fun _ _ _ => Action.Hom.ext (TopCat.ext fun _ => rfl) }, fun _ => rfl⟩

section Space

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (C : CoefficientSystem.{w, u} G) {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] (x₀ : MulAction.fixedPoints G X)

/-- `F_0CX` is a single point. -/
theorem filtration_zero :
    Subsingleton ((C.diagram x₀).spaceFiltration 0).V ∧
      Nonempty ((C.diagram x₀).spaceFiltration 0).V := by
  have := C.subsingleton_zero
  refine ⟨⟨fun a b => ?_⟩,
    ⟨Quot.mk _ ⟨⟨0, by simp⟩, (C.nonempty_zero.some, (Fin.elim0 : Fin 0 → X))⟩⟩⟩
  induction a using Quot.ind with | mk p => ?_
  induction b using Quot.ind with | mk q => ?_
  obtain ⟨⟨n, hn⟩, c, x⟩ := p
  obtain ⟨⟨n', hn'⟩, c', x'⟩ := q
  obtain rfl : n = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hn
  obtain rfl : n' = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hn'
  obtain rfl : c = c' := Subsingleton.elim c c'
  obtain rfl : x = x' := Subsingleton.elim x x'
  rfl

/-- Degenerate case of the natural filtration: for every filtration of the diagram of a
coefficient system, `F_0 = D(0)` (`D(0) → F_0` is an isomorphism of `G`-spaces). -/
theorem filtration_zero_iso (F : Filtration (C.diagram x₀)) : IsIso (F.ι 0 0 le_rfl) := by
  have := C.subsingleton_zero
  have hsub : Subsingleton ((C.diagram x₀).summand 0).V :=
    inferInstanceAs (Subsingleton ((C.space 0).V × (Fin 0 → X)))
  have h0 : ∀ n : (Diagram.multispanShape 0).R, n.1 = 0 := fun n => by
    exact_mod_cast nonpos_iff_eq_zero.mp n.2
  let c0 := Multicofork.ofπ ((C.diagram x₀).multispanIndex 0) ((C.diagram x₀).summand 0)
    (fun n => eqToHom (congrArg (C.diagram x₀).summand (h0 n)))
    (fun _ => Action.Hom.ext (TopCat.ext fun _ => @Subsingleton.elim _ hsub _ _))
  have hc0 : IsColimit c0 := Multicofork.IsColimit.mk _ (fun E => E.π ⟨0, le_rfl⟩)
    (fun E i => by
      obtain ⟨n, hn⟩ := i
      obtain rfl : n = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hn
      exact Category.id_comp _)
    (fun E m hm => (Category.id_comp m).symm.trans (hm ⟨0, le_rfl⟩))
  have key : F.ι 0 0 le_rfl = (IsColimit.coconePointUniqueUpToIso hc0 (F.isColimit 0)).hom :=
    ((IsColimit.comp_coconePointUniqueUpToIso_hom hc0 (F.isColimit 0)
      (WalkingMultispan.right ⟨0, le_rfl⟩)).symm.trans (Category.id_comp _))
  rw [key]
  exact Iso.isIso_hom _

/-- For `G` locally compact (the source's `G` is a compact Lie group), `G` acts continuously on
`F_sCX`: the diagonal action induced on the quotient is jointly continuous. -/
theorem spaceFiltration_continuous_smul [LocallyCompactSpace G] (s : ℕ∞) :
    Continuous fun p : G × ((C.diagram x₀).spaceFiltration s).V =>
      (((C.diagram x₀).spaceFiltration s).ρ p.1).hom p.2 := by
  have hs : ∀ n, Continuous fun p : G × ((C.diagram x₀).summand n).V =>
      (((C.diagram x₀).summand n).ρ p.1).hom p.2 := fun n =>
    ((C.continuous_smul n).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have h1 := (Homeomorph.sigmaProdDistrib (Y := G)
    (X := fun k : {k : ℕ // (k : ℕ∞) ≤ s} => ((C.diagram x₀).summand k.1).V)).continuous
  have h2 : Continuous fun q : Σ k : {k : ℕ // (k : ℕ∞) ≤ s},
      ((C.diagram x₀).summand k.1).V × G =>
        (⟨q.1, (((C.diagram x₀).summand q.1.1).ρ q.2.2).hom q.2.1⟩ :
          Σ k : {k : ℕ // (k : ℕ∞) ≤ s}, ((C.diagram x₀).summand k.1).V) :=
    continuous_sigma fun i => continuous_sigmaMk.comp ((hs i.1).comp continuous_swap)
  exact continuous_quot_mk.comp ((h2.comp h1).comp continuous_swap)

/-- The class `[c, x] ∈ F_sCX` of `(c, x) ∈ C(n) × Xⁿ`, `n ≤ s`. -/
def cls (s : ℕ∞) (n : ℕ) (hn : (n : ℕ∞) ≤ s) (c : (C.space n).V) (x : Fin n → X) :
    ((C.diagram x₀).spaceFiltration s).V :=
  Quot.mk _ ⟨⟨n, hn⟩, (c, x)⟩

/-- In `F_1CX`, `[c, x₀] = [φ^*c, ∗]` (`φ : ∅ ↪ {0}`): the basepoint is glued to `F_0CX`. -/
theorem basepoint_identified (c : (C.space 1).V) :
    cls C x₀ 1 1 (by simp) c (fun _ => x₀) =
      cls C x₀ 1 0 (by simp) ((C.restrict Function.Embedding.ofIsEmpty).hom c) Fin.elim0 := by
  have hx : (fun _ : Fin 1 => (x₀ : X)) = Function.extend
      (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin 1) (Fin.elim0 : Fin 0 → X) (fun _ => x₀) :=
    funext fun b => by
      rw [Function.extend_apply']
      rintro ⟨a, -⟩
      exact Fin.elim0 a
  rw [hx]
  exact (Quot.sound ⟨0, 1, Function.Embedding.ofIsEmpty, by simp, by simp,
    (c, Fin.elim0), rfl, rfl⟩).symm

/-- In `F_1CX`, `[c, x] ≠ [c₀, ∗]` for `x ≠ x₀`: only the basepoint is glued to `F_0CX`. -/
theorem nonbasepoint_not_identified (x : X) (hx : x ≠ x₀) (c : (C.space 1).V)
    (c₀ : (C.space 0).V) :
    cls C x₀ 1 1 (by simp) c (fun _ => x) ≠ cls C x₀ 1 0 (by simp) c₀ Fin.elim0 := by
  intro h
  have key := congrArg (Quot.lift (fun p : Σ n : {n : ℕ // (n : ℕ∞) ≤ 1},
      ((C.diagram x₀).summand n.1).V =>
        ∀ i, (p.2 : (C.space p.1.1).V × (Fin p.1.1 → X)).2 i = x₀)
    (fun a b hab => by
      obtain ⟨m, n, φ, hm, hn, ⟨c, y⟩, rfl, rfl⟩ := hab
      change (∀ i, y i = x₀) = ∀ b, Function.extend φ y (fun _ => (x₀ : X)) b = x₀
      refine propext ⟨fun h b => ?_, fun h a => by simpa [φ.injective.extend_apply] using h (φ a)⟩
      by_cases hb : ∃ a, φ a = b
      · obtain ⟨a, rfl⟩ := hb
        simpa [φ.injective.extend_apply] using h a
      · simp [Function.extend_apply' _ _ _ hb])) h
  have h1 : ∀ i : Fin 1, x = x₀ := cast key.symm fun i => i.elim0
  exact hx (h1 0)

end Space

section Degenerate

variable {X : Type u} (x₀ : X)

/-- A point of `X^{s+1}` is degenerate iff one of its coordinates is the basepoint. -/
theorem mem_degenerateSubspace_iff (s : ℕ) (y : Fin (s + 1) → X) :
    y ∈ degenerateSubspace x₀ s ↔ ∃ q, y q = x₀ := by
  simp only [degenerateSubspace, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨q, z, rfl⟩
    exact ⟨q, Fin.insertNth_apply_same _ _ _⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, Fin.removeNth q y, by rw [← hq]; exact Fin.insertNth_self_removeNth q y⟩

/-- `o(X^0) ⊆ X^1` is the basepoint alone. -/
theorem degenerateSubspace_zero : degenerateSubspace x₀ 0 = {fun _ => x₀} := by
  ext y
  rw [mem_degenerateSubspace_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, hq⟩
    exact funext fun i => Subsingleton.elim (α := Fin 1) q i ▸ hq
  · rintro rfl
    exact ⟨0, rfl⟩

end Degenerate

section Thom

open CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  {T : Type w} [TopologicalSpace T] (α : C(T, LinearIsometrySpace U U'))
  (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) (π : Type*) [Group π]
  [MulAction π (isometryThomCarrier α V V')] {Y : Type w'} [TopologicalSpace Y] [MulAction π Y]
  (y₀ : Y)

/-- The class `[p, y]` in `T(Λ; V, Y)` of a Thom-carrier point `p` and `y ∈ Y`. -/
def thomCls (p : isometryThomCarrier α V V') (y : Y) : relativeThomComplex α V V' π y₀ :=
  Quot.mk _ (p, y)

/-- Over `Λ = ∅` the relative Thom complex is a point. -/
theorem relativeThomComplex_subsingleton [IsEmpty T] :
    Subsingleton (relativeThomComplex α V V' π y₀) := by
  have key : ∀ q : isometryThomCarrier α V V' × Y, q.1.1.1 = .inr () := by
    rintro ⟨⟨⟨a | ⟨⟩, v⟩, hp⟩, y⟩
    · exact isEmptyElim (a : T)
    · rfl
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | mk p => ?_
  induction b using Quot.ind with | mk q => ?_
  exact Quot.sound (Or.inl ⟨Or.inl (key p), Or.inl (key q)⟩)

/-- The part over the basepoint of `Y` is collapsed: `[p, y₀] = [p', y₀]`. -/
theorem thomCls_basepoint (p p' : isometryThomCarrier α V V') :
    thomCls α V V' π y₀ p y₀ = thomCls α V V' π y₀ p' y₀ :=
  Quot.sound (Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩)

/-- `π` acts diagonally: `[g p, g y] = [p, y]`. -/
theorem thomCls_smul (g : π) (p : isometryThomCarrier α V V') (y : Y) :
    thomCls α V V' π y₀ (g • p) (g • y) = thomCls α V V' π y₀ p y := by
  unfold thomCls
  symm
  exact Quot.sound (Or.inr ⟨g, rfl⟩)

/-- For `π` acting trivially, a point of a finite fibre away from `y₀` is not the basepoint. -/
theorem thomCls_ne_basepoint (hπ : ∀ (g : π) (p : isometryThomCarrier α V V'), g • p = p)
    (hY : ∀ (g : π) (y : Y), g • y = y) (p p' : isometryThomCarrier α V V') (y : Y)
    (h₁ : p.1.1 ≠ .inr ()) (h₂ : p.1.2 ≠ ∞) (h₃ : y ≠ y₀) :
    thomCls α V V' π y₀ p y ≠ thomCls α V V' π y₀ p' y₀ := by
  intro h
  have key := congrArg (Quot.lift (fun q : isometryThomCarrier α V V' × Y =>
      q.1.1.1 = .inr () ∨ q.1.1.2 = ∞ ∨ q.2 = y₀) (fun a b hab => by
        rcases hab with ⟨ha, hb⟩ | ⟨g, rfl⟩
        · exact propext (iff_of_true ha hb)
        · obtain ⟨a, y⟩ := a
          simp only [Prod.smul_mk, hπ, hY])) h
  have : p.1.1 = .inr () ∨ p.1.2 = ∞ ∨ y = y₀ := cast key.symm (Or.inr (Or.inr rfl))
  rcases this with h | h | h <;> contradiction

end Thom

section Bundle

open MulAction

variable {Θ : Type w} [Group Θ] (σ : Subgroup Θ) {P J : Type u} [TopologicalSpace P]
  [TopologicalSpace J] [MulAction Θ P] [MulAction Θ J]

/-- The point `[p, j]` of `F = P ×_σ J`. -/
def fibreCls (p : P) (j : J) : (bundleOfFibres σ P J).left :=
  Quot.mk _ (p, j)

/-- `σ` acts diagonally on `P × J`: `[g p, g j] = [p, j]` for `g ∈ σ`. -/
theorem fibreCls_smul {g : Θ} (hg : g ∈ σ) (p : P) (j : J) :
    fibreCls σ (g • p) (g • j) = fibreCls σ p j :=
  Quot.sound ⟨⟨g, hg⟩, rfl⟩

/-- For the trivial structural group the total space is `P × J`. -/
theorem fibreCls_injective_bot {p p' : P} {j j' : J}
    (h : fibreCls (⊥ : Subgroup Θ) p j = fibreCls ⊥ p' j') : (p, j) = (p', j') := by
  obtain ⟨⟨g, hg⟩, hgb⟩ := Quotient.exact h
  obtain rfl := Subgroup.mem_bot.mp hg
  exact ((one_smul Θ (p', j')).symm.trans hgb).symm

/-- For the trivial structural group the base is `P`: `ξ[p, j] = ξ[p', j']` forces `p = p'`. -/
theorem bundleOfFibres_base_bot {p p' : P} (j j' : J)
    (h : (bundleOfFibres (⊥ : Subgroup Θ) P J).hom.hom (fibreCls ⊥ p j) =
      (bundleOfFibres ⊥ P J).hom.hom (fibreCls ⊥ p' j')) : p = p' := by
  change Quotient.mk _ p = Quotient.mk _ p' at h
  obtain ⟨⟨g, hg⟩, hgb⟩ := Quotient.exact h
  obtain rfl := Subgroup.mem_bot.mp hg
  exact ((one_smul Θ p').symm.trans hgb).symm

/-- For `σ` acting freely on `P`, the fibre of `ξ` over `[p]` is `J`: `[p, j] = [p, j']` forces
`j = j'`. -/
theorem fibreCls_injective_of_free (hfree : ∀ g ∈ σ, ∀ p : P, g • p = p → g = 1) {p : P}
    {j j' : J} (h : fibreCls σ p j = fibreCls σ p j') : j = j' := by
  obtain ⟨⟨g, hg⟩, hgb⟩ := Quotient.exact h
  obtain rfl := hfree g hg p (congrArg Prod.fst hgb)
  simpa using (congrArg Prod.snd hgb).symm

end Bundle

section Model

/-- The configuration space `F(ℝ, n)` of `n` ordered distinct points of the line. -/
abbrev ConfigSpace (n : ℕ) : Type := {c : Fin n → ℝ // Function.Injective c}

/-- `F(ℝ, n)` as an `ℝˣ`-space, `u` scaling every point: `u • c = (u c₁, …, u cₙ)`. -/
def configSpace (n : ℕ) : Action TopCat.{0} ℝˣ where
  V := TopCat.of (ConfigSpace n)
  ρ :=
    { toFun := fun u => TopCat.ofHom
        { toFun := fun c : ConfigSpace n =>
            (⟨(u : ℝ) • c.1, (smul_right_injective _ u.ne_zero).comp c.2⟩ : ConfigSpace n)
          continuous_toFun :=
            (continuous_subtype_val.const_smul (u : ℝ)).subtype_mk _ }
      map_one' := TopCat.ext fun c => Subtype.ext (one_smul ℝ c.1)
      map_mul' := fun u v => TopCat.ext fun c => Subtype.ext (mul_smul (u : ℝ) (v : ℝ) c.1) }

/-- The coefficient system of configuration spaces `C(n) = F(ℝ, n)` (May, The geometry of
iterated loop spaces, §4; `CX ≃ ΩΣX` for connected `X`), `φ^*c = c ∘ φ` forgetting the
points off the image of `φ`; `C(0)` is the empty configuration. The group is `G = ℝˣ`, acting on
every `F(ℝ, n)` by scaling (nontrivially for `n ≥ 1`). -/
def configCoefficientSystem : CoefficientSystem.{0, 0} ℝˣ where
  space := configSpace
  continuous_smul _ := ((Units.continuous_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  restrict φ :=
    { hom := TopCat.ofHom
        { toFun := fun c : ConfigSpace _ => (⟨c.1 ∘ φ, c.2.comp φ.injective⟩ : ConfigSpace _)
          continuous_toFun := Continuous.subtype_mk
            (f := fun c : ConfigSpace _ => c.1 ∘ φ)
            (continuous_pi fun i => (continuous_apply (φ i)).comp continuous_subtype_val) _ }
      comm := fun _ => rfl }
  restrict_refl _ := rfl
  restrict_trans _ _ := rfl
  subsingleton_zero := ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  nonempty_zero := ⟨⟨Fin.elim0, fun a => a.elim0⟩⟩

/-- The basepoint `0` of the line, fixed by the scaling action of `ℝˣ`. -/
def zeroFixed : MulAction.fixedPoints ℝˣ ℝ :=
  ⟨0, fun u => smul_zero (u : ℝ)⟩

/-- Diagram (1) of `CX` for the configuration system and `X = ℝ` based at `0`, `ℝˣ` acting by
scaling: `D(n) = F(ℝ, n) × ℝⁿ`, `D(φ) = F(ℝ, n) × ℝ^m`. -/
def configDiagram : Diagram (Action TopCat.{0} ℝˣ) :=
  configCoefficientSystem.diagram zeroFixed

/-- The natural filtration `F_sCX` of the configuration-space extended power of `(ℝ, 0)`, carried
by the explicit quotient `ℝˣ`-spaces `spaceFiltration`. -/
def configFiltration : Filtration configDiagram :=
  (spaceFiltration_isFiltration configDiagram).choose

/-- The model's `F_s` are the explicit spaces `F_sCX`. -/
theorem configFiltration_obj (s : ℕ∞) :
    configFiltration.obj s = configDiagram.spaceFiltration s :=
  (spaceFiltration_isFiltration configDiagram).choose_spec s

/-- The model is not degenerate: `C(2) = F(ℝ, 2)` has two distinct points. -/
theorem configCoefficientSystem_nontrivial :
    Nontrivial (configCoefficientSystem.space 2).V := by
  change Nontrivial (ConfigSpace 2)
  refine ⟨⟨(⟨![0, 1], ?_⟩ : ConfigSpace 2), (⟨![1, 0], ?_⟩ : ConfigSpace 2), ?_⟩⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro h
    have := congrArg (fun c : ConfigSpace 2 => c.1 0) h
    simp at this

/-- The model's group action is not trivial: `-1 ∈ ℝˣ` moves a configuration of `F(ℝ, 1)`. -/
theorem configCoefficientSystem_action_nontrivial :
    ∃ (u : ℝˣ) (c : (configCoefficientSystem.space 1).V),
      ((configCoefficientSystem.space 1).ρ u).hom c ≠ c := by
  refine ⟨-1, (⟨![1], fun a b _ => Subsingleton.elim a b⟩ : ConfigSpace 1), fun h => ?_⟩
  have : ((-1 : ℝˣ) : ℝ) * 1 = 1 := congrArg (fun c : ConfigSpace 1 => c.1 0) h
  norm_num at this

end Model

end ExtendedPower.Sanity
