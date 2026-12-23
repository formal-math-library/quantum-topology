import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal


noncomputable section

namespace WideningOperadicSlice

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

theorem mem_inertPreservingFunctors_of {A C S : SSet.{0}} {f : A ⟶ S} {q : C ⟶ S}
    {IA : A _⦋1⦌ → Prop} {IC : C _⦋1⦌ → Prop} (v : (relativeFunctorSpace f q) _⦋0⦌)
    (h : ∀ e, IA e → IC ((relativeFunctorSpace.toHom v).app _ e)) :
    v ∈ (edgePreservingFunctors f q IA IC).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex v ≤ edgePreservingFunctors f q IA IC := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa using h
  exact hle _ (Subcomplex.mem_ofSimplex_obj v)

theorem hom_ext_stdSimplex_of_vertex {Y : SSet.{0}} {n : ℕ} {f g : Y ⟶ Δ[n]}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext ⟨⟨k⟩⟩ y i
  have hi := congrArg (fun z : Δ[n] _⦋0⦌ => z 0)
    (h (Y.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op y))
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hi
  exact congrArg Fin.val hi

theorem stdSimplex_source_le_target {n : ℕ} (x : (Δ[n] : SSet.{0}) _⦋1⦌) :
    (Δ[n].δ 1 x) 0 ≤ (Δ[n].δ 0 x) 0 :=
  stdSimplex.monotone_apply x (Fin.zero_le 1)

theorem fin_two_eq_one_of_le {b : Fin 2} (h : 1 ≤ b) : b = 1 := by
  revert b; decide

theorem stdSimplex_one_eq_of_apply {x : (Δ[1] : SSet.{0}) _⦋0⦌} (hx : x 0 = 1) :
    x = stdSimplex.obj₀Equiv.symm 1 :=
  stdSimplex.obj₀Equiv.injective (hx.trans (stdSimplex.obj₀Equiv.{0}.apply_symm_apply 1).symm)

theorem stdSimplex_δ_zero_app {m : ℕ} (y : (Δ[0] : SSet.{0}) _⦋m⦌) (i : Fin (m + 1)) :
    ((stdSimplex.δ (0 : Fin 2)).app _ y) i = 1 := by
  rw [stdSimplex.δ_zero_eq_const]; rfl

theorem isCocartesianEdge_comp {C D B : SSet.{0}} (q : C ⟶ D) (p : D ⟶ B) (x : C _⦋1⦌)
    (hq : IsCocartesianEdge q x) (hp : IsCocartesianEdge p (q.app _ x)) :
    IsCocartesianEdge (q ≫ p) x := by
  intro n σ τ hσ sq
  have sq₁ : CommSq (σ ≫ q) Λ[n + 2, 0].ι p τ := ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨⟨l₁⟩⟩ := hp n (σ ≫ q) τ (by rw [← hσ]; rfl) sq₁
  obtain ⟨⟨l⟩⟩ := hq n σ l₁.l hσ ⟨l₁.fac_left.symm⟩
  exact ⟨⟨⟨l.l, l.fac_left, by rw [← Category.assoc, l.fac_right, l₁.fac_right]⟩⟩⟩

theorem isCocartesianEdge_toUnit_of_source_one (y : (Δ[1] : SSet.{0}) _⦋1⦌) (hy : y 0 = 1) :
    IsCocartesianEdge (toUnit (Δ[1] : SSet.{0})) y := by
  intro n σ τ hσ sq
  refine ⟨⟨⟨const (stdSimplex.obj₀Equiv.symm 1), ?_, toUnit_unique _ _⟩⟩⟩
  rw [comp_const]
  refine (hom_ext_stdSimplex_of_vertex fun w => ?_).symm
  have hc : ∀ k : Fin (n + 3), ({0, 0, k} : Finset (Fin (n + 3))).card ≤ n + 2 := fun k => by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega)
  obtain ⟨w, hw⟩ := w
  let E := horn.edge.{0} (n + 2) 0 0 (w 0) (Fin.zero_le _) (hc _)
  have h₁ : (Λ[n + 2, 0] : SSet.{0}).δ 1 E =
      (Λ[n + 2, 0] : SSet.{0}).δ 1 (horn.edge.{0} (n + 2) 0 0 1 (Fin.zero_le _) (hc 1)) :=
    Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl)
  have h₀ : (Λ[n + 2, 0] : SSet.{0}).δ 0 E = ⟨w, hw⟩ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl)
  have hle := stdSimplex_source_le_target (σ.app _ E)
  rw [← δ_naturality_apply, ← δ_naturality_apply, h₁, h₀, δ_naturality_apply, hσ] at hle
  exact (stdSimplex_one_eq_of_apply (fin_two_eq_one_of_le (hy ▸ hle))).trans
    (stdSimplex_one_eq_of_apply rfl).symm

abbrev pointOperad : 𝟙_ SSet.{0} ⟶ finPointedNerve.{0} := const (finStarVertex 1)

def vertexOneSection : Δ[0] ⟶ relativeFunctorSpace (𝟙 (𝟙_ SSet.{0})) (toUnit (Δ[1] : SSet.{0})) :=
  pullback.lift (curry (snd _ _ ≫ stdSimplex.δ 0)) (𝟙 _)
    (uncurry_injective (toUnit_unique _ _))

theorem toHom_vertexOneSection :
    relativeFunctorSpace.toHom (yonedaEquiv vertexOneSection) =
      stdSimplex.isTerminalObj₀.from _ ≫ (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) := by
  rw [relativeFunctorSpace.toHom, homOfVertex, ← yonedaEquiv_comp, Equiv.symm_apply_apply,
    vertexOneSection, pullback.lift_fst, uncurry_curry, lift_snd_assoc]

def vertexOneAlgebra : (edgePreservingFunctors (𝟙 (𝟙_ SSet.{0})) (toUnit (Δ[1] : SSet.{0}))
    (IsInertOver pointOperad) (IsInertOver (toUnit Δ[1] ≫ pointOperad)) : SSet.{0}) _⦋0⦌ :=
  ⟨yonedaEquiv vertexOneSection, mem_inertPreservingFunctors_of _ fun e he => by
    rw [toHom_vertexOneSection]
    have hq : (toUnit (Δ[1] : SSet.{0})).app _
        ((stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0).app _ e) = e :=
      congrArg (fun φ => φ.app _ e) (toUnit_unique (stdSimplex.isTerminalObj₀.from _ ≫
        stdSimplex.δ 0 ≫ toUnit (Δ[1] : SSet.{0})) (𝟙 _))
    refine ⟨?_, isCocartesianEdge_comp _ _ _ (isCocartesianEdge_toUnit_of_source_one _
      (stdSimplex_δ_zero_app _ 0)) (by rw [hq]; exact he.2)⟩
    have h₁ := he.1
    rw [← hq] at h₁
    exact h₁⟩

theorem operadicSlice_diagram_vertexOneAlgebra :
    operadicSlice.diagram (toUnit Δ[1]) pointOperad (const (X := Δ[0]) vertexOneAlgebra) =
      snd (𝟙_ SSet.{0}) Δ[0] ≫ stdSimplex.δ 0 := by
  change uncurry (const (X := Δ[0]) (yonedaEquiv vertexOneSection) ≫ pullback.fst _ _) = _
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, vertexOneSection, pullback.lift_fst,
    uncurry_curry]

theorem not_isInfinityOperad_toUnit_comp_pointOperad :
    ¬ IsInfinityOperad (toUnit (Δ[1] : SSet.{0}) ≫ pointOperad) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, -, hx, -⟩ := h 0 Fin.elim0 fun i => i.elim0
  have h₁ : (1 : ℕ) = 0 :=
    congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
  exact absurd h₁ Nat.one_ne_zero

end WideningOperadicSlice
