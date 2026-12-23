/-
Continuous maps of a simplex into the realisation of a Kan complex.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex
import Canon.Lemmas.AlgebraicTopology.KanRealization.PathFibration
import Canon.Lemmas.AlgebraicTopology.KanRealization.SerreMinimal
import Canon.Lemmas.HomotopyGroup.Contractible

/-!
# Simplicial approximation in a Kan complex

* `SSet.exists_simplex_homotopicRel`: a continuous map of the simplex into the realisation of a
  Kan complex that is simplicial on the boundary is homotopic relative to the boundary to the
  characteristic map of a simplex.

The proof is by induction on the dimension, over all Kan complexes at once: the map lifts to the
realisation of a minimal path fibration relative to a horn, and the remaining face is then
straightened in the fibre.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits Set
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped unitInterval

namespace SSet

variable {X Y E B : SSet.{u}}

/-- The realisation of a constant map is constant. -/
theorem toTop_map_const (v : Y _⦋0⦌) (z : SSet.toTop.obj X) :
    SSet.toTop.map (const v) z = simplexMap v default := by
  obtain ⟨m, x, t, rfl⟩ := exists_simplexMap_eq z
  rw [toTop_map_simplexMap]
  change simplexMap (Y.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op v) t = _
  rw [simplexMap_map]
  exact congrArg _ (Subsingleton.elim _ _)

/-- A simplicial set in which every sphere bounds has a contractible realisation. -/
theorem contractibleSpace_toTop
    (hY : ∀ (n : ℕ) (g : (∂Δ[n] : SSet.{u}) ⟶ Y), ∃ h : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ h = g)
    (y : Y _⦋0⦌) : ContractibleSpace (SSet.toTop.obj Y) := by
  classical
  let A : (Y ⊗ Δ[1] : SSet.{u}).Subcomplex := (∂Δ[1]).preimage (snd Y Δ[1])
  -- an end of the interval is constant
  have key : ∀ {m : SimplexCategoryᵒᵖ} (z : (Y ⊗ Δ[1] : SSet.{u}).obj m), z ∈ A.obj m →
      ∀ i j, stdSimplex.asOrderHom z.2 i = stdSimplex.asOrderHom z.2 j := by
    rintro ⟨⟨m⟩⟩ z hz i j
    obtain ⟨l, hl⟩ := (mem_boundary_iff_notMem_range _).1 hz
    exact (show ∀ a b l : Fin 2, a ≠ l → b ≠ l → a = b by decide) _ _ l
      (fun h => hl ⟨i, h⟩) (fun h => hl ⟨j, h⟩)
  let f : (A : SSet) ⟶ Y :=
    { app := fun m => TypeCat.ofHom fun z =>
        if stdSimplex.asOrderHom z.1.2 0 = 0 then z.1.1 else (const y : Y ⟶ Y).app m z.1.1
      naturality := fun m m' φ => ConcreteCategory.hom_ext _ _ fun z => by
        change (if stdSimplex.asOrderHom z.1.2 (φ.unop.toOrderHom 0) = 0 then Y.map φ z.1.1
            else (const y : Y ⟶ Y).app m' (Y.map φ z.1.1)) =
          Y.map φ (if stdSimplex.asOrderHom z.1.2 0 = 0 then z.1.1
            else (const y : Y ⟶ Y).app m z.1.1)
        rw [key z.1 z.2 _ 0]
        split_ifs with h
        · rfl
        · exact NatTrans.naturality_apply (const y : Y ⟶ Y) φ z.1.1 }
  obtain ⟨h, hh⟩ := exists_extend_of_boundary_extend hY A.ι f
  have hA : ∀ (v : Fin 2) (m : SimplexCategoryᵒᵖ) (x : Y.obj m),
      (lift (𝟙 Y) (const (stdSimplex.obj₀Equiv.{u}.symm v))).app m x ∈ A.obj m := by
    rintro v ⟨⟨m⟩⟩ x
    refine (mem_boundary_iff_notMem_range _).2 ⟨v + 1, ?_⟩
    rintro ⟨i, hi⟩
    exact (show ∀ v : Fin 2, v ≠ v + 1 by decide) v hi
  have h₀ : ι₀ ≫ h = 𝟙 Y := NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    (ConcreteCategory.congr_hom (congr_app hh m) ⟨_, hA 0 m x⟩).trans
      (show (if (0 : Fin 2) = 0 then x else (const y : Y ⟶ Y).app m x) = x from if_pos rfl))
  have h₁ : ι₁ ≫ h = const y := NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    (ConcreteCategory.congr_hom (congr_app hh m) ⟨_, hA 1 m x⟩).trans
      (show (if (1 : Fin 2) = 0 then x else (const y : Y ⟶ Y).app m x) = (const y).app m x from
        if_neg (by decide)))
  let w : Fin 2 → SSet.toTop.obj (Δ[1] : SSet.{u}) := fun v =>
    simplexMap (stdSimplex.obj₀Equiv.{u}.symm v) default
  have : PathConnectedSpace (_root_.stdSimplex ℝ (Fin (1 + 1))) := inferInstance
  have : PathConnectedSpace (SSet.toTop.obj (Δ[1] : SSet.{u})) :=
    (SimplexCategory.toTopHomeo.{u} ⦋1⦌).symm.surjective.pathConnectedSpace
      (SimplexCategory.toTopHomeo.{u} ⦋1⦌).symm.continuous
  obtain ⟨γ⟩ := PathConnectedSpace.joined (w 0) (w 1)
  have hend : ∀ v z, SSet.toTop.map (lift (𝟙 Y) (const (stdSimplex.obj₀Equiv.{u}.symm v))) z =
      (prodHomeomorph Y 1).symm (z, w v) := fun v z => by
    rw [Homeomorph.eq_symm_apply, prodHomeomorph_apply, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, lift_fst, lift_snd,
      CategoryTheory.Functor.map_id]
    exact Prod.ext rfl (toTop_map_const _ z)
  refine contractible_iff_id_nullhomotopic _ |>.2 ⟨simplexMap y default, ⟨{
    toFun := fun q => SSet.toTop.map h ((prodHomeomorph Y 1).symm (q.2, γ q.1))
    continuous_toFun := (SSet.toTop.map h).hom.continuous.comp
      ((prodHomeomorph Y 1).symm.continuous.comp
        (continuous_snd.prodMk (γ.continuous.comp continuous_fst)))
    map_zero_left := fun z => by
      rw [γ.source, ← hend, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      change SSet.toTop.map (ι₀ ≫ h) z = z
      rw [h₀, CategoryTheory.Functor.map_id]
      rfl
    map_one_left := fun z => by
      rw [γ.target, ← hend, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      change SSet.toTop.map (ι₁ ≫ h) z = _
      rw [h₁]
      exact toTop_map_const y z }⟩⟩

/-- If the projection of a product with a simplex is a fibration, the other factor is a Kan
complex. -/
theorem kanComplex_of_fibration_snd (n : ℕ) [Fibration (snd Y Δ[n])] : KanComplex Y := by
  let a : (⊤_ SSet.{u}) ⟶ Δ[n] := const (stdSimplex.obj₀Equiv.{u}.symm 0)
  have h : RetractArrow (terminal.from Y) (snd Y Δ[n]) :=
    { i := Arrow.homMk (lift (𝟙 Y) (const (stdSimplex.obj₀Equiv.{u}.symm 0))) a (by simp [a])
      r := Arrow.homMk (fst Y Δ[n]) (terminal.from _) (terminal.hom_ext _ _)
      retract := Arrow.hom_ext _ _ (lift_fst _ _) (terminal.hom_ext _ _) }
  refine (isFibrant_iff _).2 ((fibration_iff _).2 ?_)
  exact MorphismProperty.of_retract h ((fibration_iff _).1 inferInstance)

/-- A minimal fibration pulls back to every simplex as a product with a Kan complex. -/
theorem IsMinimalKanFibration.exists_isPullback_snd {p : E ⟶ B} (hp : IsMinimalKanFibration p)
    {n : ℕ} (z : B _⦋n⦌) : ∃ (F : SSet.{u}) (θ : F ⊗ Δ[n] ⟶ E),
      KanComplex F ∧ IsPullback θ (snd F Δ[n]) p (yonedaEquiv.symm z) := by
  obtain ⟨ρ, hρ, -⟩ := hp.exists_isPullback_prod (yonedaEquiv.symm z)
  have h := hρ.of_iso (β_ _ Δ[n]).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (fst' := (β_ _ Δ[n]).hom ≫ ρ) (snd' := snd _ Δ[n]) (f' := p) (g' := yonedaEquiv.symm z)
    (by simp) (by simp) (by simp) (by simp)
  have := (hp.of_isPullback h).fibration
  exact ⟨_, _, kanComplex_of_fibration_snd n, h⟩

/-- The minimal subfibration of the path fibration: every sphere in its total space bounds, and
its image contains the simplices starting at the base point. -/
theorem exists_minimal_pathFibration [KanComplex X] (v : X _⦋0⦌) :
    ∃ (E : SSet.{u}) (p : E ⟶ X), IsMinimalKanFibration p ∧ Nonempty (E _⦋0⦌) ∧
      (∀ (n : ℕ) (g : (∂Δ[n] : SSet.{u}) ⟶ E), ∃ h : Δ[n] ⟶ E, ∂Δ[n].ι ≫ h = g) ∧
      ∀ {m : ℕ} (x : X _⦋m⦌), X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x = v →
        ∃ y, p.app _ y = x := by
  obtain ⟨M, r, -, hMr, hrp, hmin, -⟩ := exists_minimal_retract (pathProj X v)
  let v₀ : (pathSSet X v) _⦋0⦌ := pathMk (X.σ (0 : Fin 1) v) (vertex_σ v)
  refine ⟨M, M.ι ≫ pathProj X v, hmin, ⟨r.app _ v₀⟩, fun n g => ?_, fun {m} x hx => ?_⟩
  · obtain ⟨h, hh⟩ := exists_boundary_extend_pathSSet (g ≫ M.ι)
    exact ⟨h ≫ r, by rw [reassoc_of% hh, hMr, Category.comp_id]⟩
  · obtain ⟨y, hy⟩ := mem_range_pathProj_of_vertex x v₀ (by
      rw [hx, pathProj_app, pathVal_pathMk]
      exact δ_comp_σ_self_apply 0 v)
    exact ⟨r.app _ y, (ConcreteCategory.congr_hom (congr_app hrp _) y).trans hy⟩

/-- A continuous map of the simplex into the realisation of a Kan complex that is simplicial on
the boundary is homotopic relative to the boundary to the characteristic map of a simplex. -/
theorem exists_simplex_homotopicRel {n : ℕ} : ∀ {X : SSet.{u}} [KanComplex X]
    (g : (∂Δ[n] : SSet.{u}) ⟶ X) (f : C(_root_.stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj X)),
    (∀ {m : ℕ} (x : (∂Δ[n] : SSet.{u}) _⦋m⦌) t,
      f (_root_.stdSimplex.map (stdSimplex.asOrderHom x.1) t) = simplexMap (g.app _ x) t) →
    ∃ s : X _⦋n⦌, ∂Δ[n].ι ≫ yonedaEquiv.symm s = g ∧
      f.HomotopicRel (simplexMap s) {x | ∃ i, x.1 i = 0} := by
  induction n with
  | zero =>
    intro X _ g f hf
    obtain ⟨m, z₀, t, ht⟩ := exists_simplexMap_eq (f default)
    refine ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z₀, boundary.hom_ext₀, ?_⟩
    obtain ⟨γ⟩ : Joined t (_root_.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) default) :=
      (inferInstance : PathConnectedSpace (_root_.stdSimplex ℝ (Fin (m + 1)))).joined _ _
    refine ⟨{
      toFun := fun z => simplexMap z₀ (γ z.1)
      continuous_toFun := (simplexMap z₀).continuous.comp (γ.continuous.comp continuous_fst)
      map_zero_left := fun x => by
        rw [γ.source, ht]
        exact congrArg f (Subsingleton.elim _ _)
      map_one_left := fun x => by
        rw [γ.target, simplexMap_map]
        exact congrArg (fun y => simplexMap z₀ (_root_.stdSimplex.map _ y)) (Subsingleton.elim _ _)
      prop' := fun r x ⟨i, hi⟩ => by
        exfalso
        have h1 := x.2.2
        rw [Fin.sum_univ_one] at h1
        rw [Subsingleton.elim (α := Fin 1) i 0] at hi
        simp [hi] at h1 }⟩
  | succ n ih =>
    intro X _ g f hf
    have hface : ∀ i t, f (_root_.stdSimplex.map (Fin.succAbove i) t) =
        simplexMap (yonedaEquiv (boundary.ι i ≫ g)) t := fun i t =>
      hf (yonedaEquiv (boundary.ι i)) t
    have hle : Λ[n + 1, 0] ≤ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) := fun m x hx => by
      obtain ⟨⟨m⟩⟩ := m
      rw [mem_horn_iff_notMem_range] at hx
      obtain ⟨j, hj, hjx⟩ := hx
      exact (mem_boundary_iff_notMem_range x).2 ⟨j, hjx⟩
    obtain ⟨φ, hφ⟩ := KanComplex.hornFilling (Subcomplex.homOfLE hle ≫ g)
    let h₀ : X _⦋n + 1⦌ := yonedaEquiv φ
    have hh₀ : ∀ i, i ≠ 0 → X.δ i h₀ = yonedaEquiv (boundary.ι i ≫ g) := fun i hi => by
      rw [← InfinityCat.yonedaEquiv_δ_comp, ← horn.ι_ι 0 i hi, Category.assoc, ← hφ]
      rfl
    obtain ⟨E, p, hmin, ⟨y₀⟩, hE', hsurj⟩ :=
      exists_minimal_pathFibration (X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op h₀)
    have hp := isSerreFibration_toTop_map hmin
    have hE : ContractibleSpace (SSet.toTop.obj E) := contractibleSpace_toTop hE' y₀
    have hfill : ∀ (m : ℕ) (g : (∂Δ[m + 1] : SSet.{u}) ⟶ E), ∃ s, ∂Δ[m + 1].ι ≫ s = g :=
      fun m => hE' (m + 1)
    obtain ⟨τ, hτ⟩ := hsurj h₀ rfl
    let s₀ : X _⦋n⦌ := yonedaEquiv (boundary.ι 0 ≫ g)
    -- the chart over the face
    obtain ⟨Φ, θ, hΦ, hθ⟩ := hmin.exists_isPullback_snd s₀
    obtain ⟨a, ha, hrange, hval⟩ := exists_simplex_chart p s₀ hθ
    have hproj : ∀ w, SSet.toTop.map p (a w) = simplexMap s₀ w.2 := fun w => by
      have h1 : (a w, w.2) ∈ range (fun z => (a z, z.2)) := mem_range_self w
      rwa [hrange] at h1
    obtain ⟨F, hF, hpF⟩ := exists_lift_simplexMap p hp τ f fun i hi t => by
      rw [hτ, hh₀ i hi, hface i t]
    -- the lift of the boundary of the face
    let e : (∂Δ[n] : SSet.{u}) ⟶ E := ∂Δ[n].ι ≫ yonedaEquiv.symm (E.δ 0 τ)
    have hmem : ∀ {m : ℕ} (x : (∂Δ[n] : SSet.{u}) _⦋m⦌),
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ SimplexCategory.δ 0) ∈
          (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := fun {m} x => by
      obtain ⟨l, hl⟩ := (mem_boundary_iff_notMem_range x.1).1 x.2
      refine (mem_horn_iff_notMem_range _ _).2
        ⟨l.succ, Fin.succ_ne_zero _, fun ⟨a, ha⟩ => hl ⟨a, ?_⟩⟩
      exact Fin.succ_injective _ ha
    have he : e ≫ p = ∂Δ[n].ι ≫ yonedaEquiv.symm s₀ := by
      refine NatTrans.ext (funext fun m => ?_)
      obtain ⟨⟨m⟩⟩ := m
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      change p.app _ (E.map (stdSimplex.objEquiv x.1).op (E.δ 0 τ)) =
        X.map (stdSimplex.objEquiv x.1).op (yonedaEquiv (boundary.ι 0 ≫ g))
      have h := ConcreteCategory.congr_hom (congr_app hφ (op ⦋m⦌)) ⟨_, hmem x⟩
      calc p.app _ (E.map (stdSimplex.objEquiv x.1).op (E.map (SimplexCategory.δ 0).op τ))
          = X.map (stdSimplex.objEquiv x.1).op (X.map (SimplexCategory.δ 0).op h₀) := by
            rw [← hτ]
            exact (NatTrans.naturality_apply p _ _).trans
              (congrArg _ (NatTrans.naturality_apply p _ τ))
        _ = φ.app (op ⦋m⦌) (stdSimplex.objEquiv.symm
              (stdSimplex.objEquiv x.1 ≫ SimplexCategory.δ 0)) := by
            change X.map _ (X.map _ (yonedaEquiv φ)) = _
            rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
            rfl
        _ = g.app (op ⦋m⦌) ⟨_, hle _ (hmem x)⟩ := h.symm
        _ = _ := by
            rw [yonedaEquiv_naturality]
            rfl
    obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : (∂Δ[n] : SSet.{u}) ⟶ Φ, ∀ {m : ℕ}
        (x : (∂Δ[n] : SSet.{u}) _⦋m⦌), θ.app _ (ψ₀.app _ x, x.1) = e.app _ x := by
      refine ⟨hθ.lift e ∂Δ[n].ι he ≫ fst _ _, fun {m} x => ?_⟩
      refine Eq.trans (b := θ.app _ ((hθ.lift e ∂Δ[n].ι he).app _ x)) (congrArg (θ.app _) ?_)
        (ConcreteCategory.congr_hom (congr_app (hθ.lift_fst e ∂Δ[n].ι he) (op ⦋m⦌)) x)
      have hl := ConcreteCategory.congr_hom (congr_app (hθ.lift_snd e ∂Δ[n].ι he) (op ⦋m⦌)) x
      exact Prod.ext rfl hl.symm
    let F₀ : C(_root_.stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj E) :=
      F.comp ⟨_root_.stdSimplex.map (Fin.succAbove 0), _root_.stdSimplex.continuous_map _⟩
    choose φ₁ hφ₁ using fun t => show (F₀ t, t) ∈ range fun z => (a z, z.2) by
      rw [hrange]
      change SSet.toTop.map p (F₀ t) = simplexMap s₀ t
      rw [← hface 0 t, ← hpF]
      rfl
    have hφ₁c : Continuous φ₁ := by
      rw [ha.isEmbedding.continuous_iff]
      exact (funext hφ₁ : (fun z => (a z, z.2)) ∘ φ₁ = fun t => (F₀ t, t)) ▸
        F₀.continuous.prodMk continuous_id
    let φ₀ : C(_root_.stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj Φ) :=
      ⟨fun t => (φ₁ t).1, continuous_fst.comp hφ₁c⟩
    have hφ₀ : ∀ t, F₀ t = a (φ₀ t, t) := fun t => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hφ₁ t)
      rw [← h1]
      exact congrArg a (Prod.ext rfl h2)
    obtain ⟨ψ, hψ, ⟨H⟩⟩ := ih ψ₀ φ₀ fun {m} x t => by
      refine congrArg Prod.fst (ha.injective
        (a₁ := (φ₀ (_root_.stdSimplex.map (stdSimplex.asOrderHom x.1) t),
          _root_.stdSimplex.map (stdSimplex.asOrderHom x.1) t))
        (a₂ := (simplexMap (ψ₀.app _ x) t, _root_.stdSimplex.map (stdSimplex.asOrderHom x.1) t))
        (Prod.ext ?_ rfl))
      change a _ = a _
      rw [← hφ₀]
      change F (_root_.stdSimplex.map (Fin.succAbove 0)
        (_root_.stdSimplex.map (stdSimplex.objEquiv x.1) t)) =
          a (_, _root_.stdSimplex.map (stdSimplex.objEquiv x.1) t)
      rw [hval (ψ₀.app _ x, x.1), hψ₀]
      change _ = simplexMap (E.map (stdSimplex.objEquiv x.1).op (E.δ 0 τ)) t
      rw [simplexMap_map, simplexMap_δ]
      refine hF _ ?_
      obtain ⟨l, hl⟩ := (mem_boundary_iff_notMem_range x.1).1 x.2
      refine ⟨l.succ, Fin.succ_ne_zero _, ?_⟩
      rw [← Fin.succAbove_zero_apply, _root_.stdSimplex.map_succAbove_apply]
      by_contra hne
      obtain ⟨a, ha, -⟩ := (stdSimplex_map_pos_iff _ t l).1
        (lt_of_le_of_ne ((_root_.stdSimplex.map _ t).2.1 l) (Ne.symm hne))
      exact hl ⟨a, ha⟩
    obtain ⟨ρ, hρ0, hρ, hhom⟩ := exists_simplex_homotopicRel_of_lift p
      (fun k hk y => have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        HomotopyGroup.subsingleton_of_contractibleSpace y) hfill τ F hF
      (θ.app _ (ψ, stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) (by
        refine NatTrans.ext (funext fun m => ?_)
        obtain ⟨⟨m⟩⟩ := m
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have h1 : (Φ ⊗ Δ[n] : SSet.{u}).map (stdSimplex.objEquiv x.1).op
            (ψ, stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = (ψ₀.app _ x, x.1) :=
          Prod.ext (show Φ.map (stdSimplex.objEquiv x.1).op ψ = _ from
              ConcreteCategory.congr_hom (congr_app hψ (op ⦋m⦌)) x)
            (show (Δ[n] : SSet.{u}).map (stdSimplex.objEquiv x.1).op
                (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = x.1 from
              stdSimplex.objEquiv.injective (Category.comp_id (stdSimplex.objEquiv x.1)))
        change E.map (stdSimplex.objEquiv x.1).op (θ.app _ _) =
          E.map (stdSimplex.objEquiv x.1).op (E.δ 0 τ)
        refine ((NatTrans.naturality_apply θ _ _).symm.trans
          ((congrArg (θ.app _) h1).trans (hψ₀ x))).trans ?_
        rfl) {
        toFun := fun z => a (H z, z.2)
        continuous_toFun := a.continuous.comp (H.continuous.prodMk continuous_snd)
        map_zero_left := fun t => by rw [H.apply_zero]; exact (hφ₀ t).symm
        map_one_left := fun t => by
          rw [H.apply_one]
          refine Eq.trans (congrArg (fun w => a (simplexMap ψ t, w)) ?_)
            (hval (ψ, stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) t)
          change t = _root_.stdSimplex.map
            (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) t
          rw [Equiv.apply_symm_apply]
          exact (_root_.stdSimplex.map_id_apply t).symm
        prop' := fun r t ht => by
          change a (H (r, t), t) = _
          rw [H.eq_fst r ht]
          exact (hφ₀ t).symm } fun z => by
        change SSet.toTop.map p (a (H z, z.2)) = _
        rw [hproj, ← hface 0 z.2, ← hpF]
        rfl
    refine ⟨ρ, ?_, hpF ▸ hhom⟩
    refine boundary.hom_ext fun i => yonedaEquiv.injective ?_
    rw [boundary.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    by_cases hi : i = 0
    · subst hi
      let q : (Φ ⊗ Δ[n] : SSet.{u}) _⦋n⦌ := (ψ, stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
      have hq := ConcreteCategory.congr_hom (congr_app hθ.w (op ⦋n⦌)) q
      refine hρ0.trans (hq.trans ?_)
      change X.map (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).op s₀ = _
      simp [s₀]
    · rw [hρ i hi, hτ, hh₀ i hi]

end SSet
