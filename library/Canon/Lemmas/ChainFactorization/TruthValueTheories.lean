/-
Symmetric monoidal functors on unions of cubes and on framed manifolds with values in truth values.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.FactorizationHomology.ChiralHomology
import Canon.Lemmas.FactorizationHomology.ChiralFunctorUnderlying
import Canon.Lemmas.FactorizationHomology.ChiralInvariant
import Canon.Lemmas.FactorizationHomology.CompactPart
import Canon.Lemmas.FactorizationHomology.CubeInvariant
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.Properties.Exact
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.HigherCat.TruthValuesPower
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Algebras and theories in truth values

In truth values with disjunction an algebra over unions of cubes is one truth value, and a
symmetric monoidal functor of framed manifolds is determined by the truth values at the manifolds.

## Main definitions and results

* `ChainFactorization.TruthValueTheories.functorWith`: `A` to the functor “`A` and contains a
  cube, or `Q`”; `truthFunctor` is the case without `Q`.
* `ChainFactorization.TruthValueTheories.exists_restriction`: restriction to unions of cubes.
* `ChainFactorization.TruthValueTheories.any_of_transformation`: along a natural transformation
  truth values can only grow.
-/

noncomputable section

namespace ChainFactorization.TruthValueTheories

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat FactorizationHomology

variable {d n : ℕ} {C D V : SSet.{1}} {p : C ⟶ NFin.{1}} {p' : D ⟶ NFin.{1}} {q : V ⟶ NFin.{1}}
/-- The vertex of a family of unions of cubes. -/
def cubesVertex {m : ℕ} (k : Fin m → ℕ) : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌ :=
  ⟨FrOp.vertex (FrFam.of fun i => (Sum.inl (k i) : Piece n)),
    (vertex_mem_cubeFamilies_iff _).2 fun _ => ⟨_, rfl⟩⟩


/-- Composition on the vertices of the internal hom. -/
theorem ihom_map_vertex {E : SSet.{1}} (q : V ⟶ E) (F : C ⟶ V) :
    ((ihom C).map q).app (op ⦋0⦌) (homVertexEquiv C V F) = homVertexEquiv C E (F ≫ q) :=
  rfl

/-- A symmetric monoidal functor is a vertex of the simplicial set of them. -/
theorem vertex_mem_funTensor (p : C ⟶ NFin.{1}) (q : V ⟶ NFin.{1}) {F : C ⟶ V}
    (h : IsSymMonFunctor p q F) :
    homVertexEquiv C V F ∈ (FunTensor p q).obj (op ⦋0⦌) := by
  refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
  · rw [vertex_mem_fibre_iff, ihom_map_vertex, h.1]
  · change IsSymMonFunctor p q ((homVertexEquiv C V).symm (homVertexEquiv C V F))
    rwa [Equiv.symm_apply_apply]

/-- The vertex of a map is the simplex of its curried form. -/
theorem homVertexEquiv_eq_curry (F : C ⟶ V) :
    homVertexEquiv C V F = yonedaEquiv (MonoidalClosed.curry (fst C Δ[0] ≫ F)) := by
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- A functor composed with a map, at a vertex of a restriction along the map. -/
theorem restriction_vertex {f : C ⟶ D}
    {R : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})}
    (h : R ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V)
    (x : (FunTensor p' q : SSet.{1}) _⦋0⦌) :
    (homVertexEquiv C V).symm (R.app _ x).1 = f ≫ (homVertexEquiv D V).symm x.1 :=
  (congrArg (homVertexEquiv C V).symm (congrArg (fun φ => φ.app _ x) h :)).trans
    (HigherCat.homVertexEquiv_symm_pre_app f V x.1)

/-! ### Maps into simplicial sets of symmetric monoidal functors -/

theorem curry_fst_comp {A X T : SSet.{1}} (φ : A ⟶ T) :
    MonoidalClosed.curry (fst A X ≫ φ) = SSet.const (homVertexEquiv A T φ) := by
  have h : fst A X = A ◁ (SSet.const (yonedaEquiv (𝟙 Δ[0])) : X ⟶ Δ[0]) ≫ fst A Δ[0] :=
    (whiskerLeft_fst A _).symm
  rw [h, Category.assoc, MonoidalClosed.curry_natural_left,
    homVertexEquiv_eq_curry]
  refine (const_comp _ _).trans ?_
  congr 1

theorem uncurry_ι_comp (p : C ⟶ NFin.{1}) (q : V ⟶ NFin.{1}) :
    MonoidalClosed.uncurry (FunTensor p q).ι ≫ q = fst C _ ≫ p := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry, curry_fst_comp]
  exact Subcomplex.homOfLE (inf_le_left : FunTensor p q ≤ _) ≫=
    fibre_ι_comp ((ihom C).map q) (homVertexEquiv C NFin p)

/-- The map to symmetric monoidal functors given by a map of two variables. -/
def toFunTensor {X : SSet.{1}} (g : C ⊗ X ⟶ V) (hg : g ≫ q = fst C X ≫ p)
    (hv : ∀ x : X _⦋0⦌, IsSymMonFunctor p q (lift (𝟙 C) (SSet.const x) ≫ g)) :
    X ⟶ (FunTensor p q : SSet.{1}) :=
  Subcomplex.lift (MonoidalClosed.curry g) (le_inf
    (range_le_fibre _ _ _ (by rw [← MonoidalClosed.curry_natural_right, hg, curry_fst_comp]))
    (range_le_fullSubcomplex _ fun x => by
      change IsSymMonFunctor p q ((homVertexEquiv C V).symm ((MonoidalClosed.curry g).app _ x))
      rw [InfinityCat.homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
      exact hv x))

theorem isSymMonFunctor_of_vertex (x : (FunTensor p q : SSet.{1}) _⦋0⦌) :
    IsSymMonFunctor p q ((homVertexEquiv C V).symm x.1) :=
  (vertex_mem_fullSubcomplex_iff _).1 x.2.2

/-- In a triangle of truth values over a map followed by an identity, the first edge is coCartesian
if the long one is. -/
theorem isCoCartesianEdge_of_triangle {G : (nerve PropFam.{1}) _⦋2⦌} {m l : ℕ}
    {α : FinPtd.of.{1} m ⟶ FinPtd.of l}
    (hi : PropFam.proj.app _ G = ComposableArrows.mk₂ α (𝟙 _))
    (hc : IsCoCartesianEdge PropFam.proj.{1} ((nerve PropFam.{1}).δ 1 G)) :
    IsCoCartesianEdge PropFam.proj.{1} ((nerve PropFam.{1}).δ 2 G) := by
  obtain ⟨⟨⟨m', x⟩⟩, ⟨⟨l₁, y⟩⟩, ⟨⟨l₂, z⟩⟩, u, v, rfl⟩ := ComposableArrows.mk₂_surjective G
  obtain rfl : m' = m := congrArg ULift.down (Functor.congr_obj hi 0)
  obtain rfl : l₁ = l := congrArg ULift.down (Functor.congr_obj hi 1)
  obtain rfl : l₂ = l₁ := congrArg ULift.down (Functor.congr_obj hi 2)
  replace hc := (PropFam.isCoCartesianEdge_iff _).1
    ((congrArg (IsCoCartesianEdge PropFam.proj.{1}) (nerve.δ₁_mk₂_eq u v)).mp hc)
  refine (congrArg (IsCoCartesianEdge PropFam.proj.{1}) (nerve.δ₂_mk₂_eq u v)).mpr
    (PropFam.isCoCartesianEdge_of_forall_mem u fun b hb => ?_)
  have hv : ∀ c, v.1 c = some c := fun c => congrFun (eq_of_heq (congr_arg_heq
    (fun T : ComposableArrows FinPtd.{1} 2 => T.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
      hi :) : v.1 = some) c
  obtain ⟨a, ha, hx⟩ := (hc b).1 (v.2 b b (hv b) hb)
  refine ⟨a, ?_, hx⟩
  obtain ⟨c, hc', hcb⟩ := Option.bind_eq_some_iff.1 ha
  rw [hv c] at hcb
  rw [hc', Option.some_injective _ hcb]

/-- In truth values the restriction of a symmetric monoidal functor of framed manifolds to the
unions of cubes is symmetric monoidal. -/
theorem isSymMonFunctor_restrict {F : FrOp.{1} n ⟶ nerve PropFam.{1}}
    (hF : IsSymMonFunctor (FrOp.proj.{1} n) PropFam.proj F) :
    IsSymMonFunctor (cubeFamilies.proj.{1} n) PropFam.proj ((cubeFamilies.{1} n).ι ≫ F) := by
  classical
  refine ⟨by rw [Category.assoc, hF.1], fun ⟨ε, hm⟩ hε => ?_⟩
  obtain ⟨X, ⟨⟨l⟩, P⟩, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ ε
  obtain ⟨hX, hY, hr⟩ := pieces_of_edge_mem_cubeFamilies f hm
  obtain ⟨⟨m⟩, R⟩ := X
  obtain ⟨k, rfl⟩ : ∃ k : Fin m → ℕ, R = fun i => (Sum.inl (k i) : Piece n) :=
    ⟨_, funext fun i => (hX i).choose_spec⟩
  let α : Fin m → Option (Fin l) := FrFam.Hom.index f
  let e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃
      Fin (Nat.card (Σ i : {i // α i = some j}, Fin (k i))) := fun j => Finite.equivFin _
  let g := RectFam.unionHom.{1} (n := n) e
  have hge : FrFam.Hom.IsExact g.1 := by
    intro j
    have hiff : ∀ i, FrFam.Hom.index g.1 i = some j ↔ α i = some j := fun i => by
      rw [RectFam.index_unionHom]; exact Iff.rfl
    have he : ∀ i : {i // FrFam.Hom.index g.1 i = some j},
        FrFam.Hom.emb g.1 i.2 = Emb1.inclCubes (e j) ⟨i.1, (hiff i.1).1 i.2⟩ := fun i =>
      FrFam.Hom.emb_eq _ (RectFam.unionSlot_of_some e ((hiff i.1).1 i.2))
    have hu := Emb1.isUnion_inclCubes (n := n) (e j)
    refine ⟨FrFam.Hom.disjoint_emb _, fun z => ?_, fun i => by rw [he]; exact hu.hasSmoothInverse _⟩
    obtain ⟨⟨i, hi⟩, p, hp⟩ := hu.exists_map_eq z
    exact ⟨⟨i, (hiff i).2 hi⟩, p, by rw [he]; exact hp⟩
  obtain ⟨σ, h2, h1, hσ⟩ := hε.exists_two_simplex
    ⟨(FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g.1),
      edge_mem_cubeFamilies g.1 (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) g.2⟩
    (Subtype.ext ((FrOp.δ_one_ofNerve_app_mk₁ g.1).trans (FrOp.δ_one_ofNerve_app_mk₁ f).symm))
    (ComposableArrows.mk₂ ((FrFam.indexFunctor n).map f) (𝟙 _))
    ((nerve.δ₂_mk₂_eq _ _).trans (FrOp.proj_app_edge f).symm)
    ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁
      ((Category.comp_id _).trans (RectFam.index_unionHom e).symm)).trans
        (FrOp.proj_app_edge g.1).symm))
  have hδ : ∀ i, (nerve PropFam.{1}).δ i (F.app _ σ.1) =
      F.app _ ((cubeFamilies.{1} n : SSet.{1}).δ i σ).1 := fun i =>
    (SSet.δ_naturality_apply F i σ.1).symm
  have key := isCoCartesianEdge_of_triangle (G := F.app _ σ.1)
    ((congrArg (fun φ => φ.app _ σ.1) hF.1 :).trans hσ)
    (by rw [hδ, h1]; exact hF.2 _ (FrOp.isCoCartesianEdge_of_isExact hge))
  rw [hδ, h2] at key
  exact key


/-- Restriction to the unions of cubes exists in truth values. -/
theorem exists_restriction :
    ∃ R : (FunTensor (FrOp.proj.{1} n) PropFam.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} n) PropFam.proj : SSet.{1}),
      R ≫ (FunTensor _ _).ι = (FunTensor _ _).ι ≫ (MonoidalClosed.pre (cubeFamilies.{1} n).ι).app _ := by
  refine ⟨toFunTensor ((cubeFamilies.{1} n).ι ▷ _ ≫ MonoidalClosed.uncurry
    (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι) ?_ (fun x => ?_), ?_⟩
  · rw [Category.assoc, uncurry_ι_comp, whiskerRight_fst_assoc]
  · have hx := isSymMonFunctor_of_vertex x
    have h := isSymMonFunctor_restrict hx
    have e : (homVertexEquiv (FrOp.{1} n) (nerve PropFam.{1})).symm x.1 =
        lift (𝟙 (FrOp.{1} n)) (SSet.const x) ≫
          MonoidalClosed.uncurry (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι :=
      InfinityCat.homVertexEquiv_symm_app (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι x
    have e' : lift (𝟙 (cubeFamilies.{1} n : SSet.{1})) (SSet.const x) ≫
        (cubeFamilies.{1} n).ι ▷ _ = (cubeFamilies.{1} n).ι ≫ lift (𝟙 _) (SSet.const x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [comp_const]
    rw [← Category.assoc, e', Category.assoc, ← e]
    exact h
  · exact (Subcomplex.lift_ι _ _).trans (MonoidalClosed.curry_pre_app _ _).symm

/-! ### Algebras in truth values -/

/-- CoCartesian edges of truth values over one map: the sources determine the targets. -/
theorem obj_one_eq_of_isCoCartesianEdge {E E' : ComposableArrows PropFam.{1} 1}
    (hE : IsCoCartesianEdge PropFam.proj.{1} E) (hE' : IsCoCartesianEdge PropFam.proj.{1} E')
    (hi : E ⋙ PropFam.index = E' ⋙ PropFam.index) (h0 : E.obj 0 = E'.obj 0) :
    E.obj 1 = E'.obj 1 := by
  obtain ⟨X, ⟨⟨m, y⟩⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective E
  obtain ⟨X', ⟨⟨m', y'⟩⟩, f', rfl⟩ := ComposableArrows.mk₁_surjective E'
  obtain rfl : X = X' := h0
  obtain rfl : m = m' := congrArg ULift.down (Functor.congr_obj hi 1)
  have hh : f.1 = f'.1 := eq_of_heq (congr_arg_heq
    (fun F : ComposableArrows FinPtd.{1} 1 => F.map (homOfLE (Fin.zero_le (1 : Fin 2)))) hi :)
  have h := (PropFam.isCoCartesianEdge_iff f).1 hE
  have h' := (PropFam.isCoCartesianEdge_iff f').1 hE'
  change PropFam.of y = PropFam.of y'
  congr 1
  funext b
  exact propext ((h b).trans ((by rw [hh]) : _ ↔ _) |>.trans (h' b).symm)

/-- The member `a` of the source of a coCartesian edge over the map that keeps `a` alone is the
target. -/
theorem mem_iff_any_of_rho {E : ComposableArrows PropFam.{1} 1}
    (hE : IsCoCartesianEdge PropFam.proj.{1} E) {m : ℕ} (a : Fin m)
    (hi : E ⋙ PropFam.index = ComposableArrows.mk₁ (FinPtd.rho.{1} m a))
    (hm : (E.obj 0).card = m) : (E.obj 0).mem (Fin.cast hm.symm a) ↔ (E.obj 1).any := by
  obtain ⟨⟨⟨m', x⟩⟩, ⟨⟨l, y⟩⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective E
  obtain rfl : m' = m := hm
  obtain rfl : l = 1 := congrArg ULift.down (Functor.congr_obj hi 1)
  have hh : f.1 = FinPtd.rho.{1} m' a := eq_of_heq (congr_arg_heq
    (fun F : ComposableArrows FinPtd.{1} 1 => F.map (homOfLE (Fin.zero_le (1 : Fin 2)))) hi :)
  have h := (PropFam.isCoCartesianEdge_iff f).1 hE
  refine ⟨fun hx => ⟨(0 : Fin 1), (h _).2 ⟨a, by simp [hh, FinPtd.rho], hx⟩⟩, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨c, hc, hx⟩ := (h b).1 hb
  rw [hh] at hc
  obtain rfl : c = a := by
    by_contra hne
    simp [FinPtd.rho, hne] at hc
  exact hx

variable {M M' : (cubeFamilies.{1} n : SSet.{1}) ⟶ nerve PropFam.{1}}

theorem app_index (hM : IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj M)
    {m : SimplexCategoryᵒᵖ}
    (e : (cubeFamilies.{1} n : SSet.{1}).obj m) :
    M.app m e ⋙ PropFam.index = (cubeFamilies.proj n).app m e :=
  congrArg (fun φ => φ.app m e) hM.1

theorem card_app_cubesVertex (hM : IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj M) {m : ℕ}
    (k : Fin m → ℕ) : ((M.app _ (cubesVertex k)).obj 0).card = m :=
  congrArg ULift.down ((Functor.congr_obj ((app_index hM (cubesVertex k)).trans
    (FrOp.proj_vertex _)) 0 :))

/-- Over every map of pointed sets there is an edge of unions of cubes on which two algebras with
the same value at the source have the same value at the target. -/
theorem app_cubesVertex_eq_of_map (hM : IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj M)
    (hM' : IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj M') {m l : ℕ} (k : Fin m → ℕ)
    (α : Fin m → Option (Fin l)) (h : M.app _ (cubesVertex k) = M'.app _ (cubesVertex k)) :
    M.app _ (cubesVertex fun j => ∑ i with α i = some j, k i) =
      M'.app _ (cubesVertex fun j => ∑ i with α i = some j, k i) := by
  obtain ⟨N, f, hf, hN, -, hc⟩ := exists_isCoCartesianEdge_cubeFamilies.{1} (n := n) k α
  obtain rfl : N = fun j => ∑ i with α i = some j, k i := funext hN
  have h1 : (cubeFamilies.{1} n : SSet.{1}).δ 1 ⟨_, hf⟩ = cubesVertex k :=
    Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ f)
  have h0 : (cubeFamilies.{1} n : SSet.{1}).δ 0 ⟨_, hf⟩ =
      cubesVertex fun j => ∑ i with α i = some j, k i :=
    Subtype.ext (FrOp.δ_zero_ofNerve_app_mk₁ f)
  have key : ∀ (φ : (cubeFamilies.{1} n : SSet.{1}) ⟶ nerve PropFam.{1}),
      (φ.app _ (cubesVertex k)).obj 0 = (φ.app _ ⟨_, hf⟩).obj 0 ∧
      (φ.app _ (cubesVertex fun j => ∑ i with α i = some j, k i)).obj 0 =
        (φ.app _ ⟨_, hf⟩).obj 1 := fun φ =>
    ⟨(congrArg (fun v => (φ.app _ v).obj 0) h1.symm).trans
      ((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0)
        (SSet.δ_naturality_apply φ 1 ⟨_, hf⟩) :).trans rfl),
     (congrArg (fun v => (φ.app _ v).obj 0) h0.symm).trans
      ((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0)
        (SSet.δ_naturality_apply φ 0 ⟨_, hf⟩) :).trans rfl)⟩
  exact ComposableArrows.ext₀ ((key M).2.trans ((obj_one_eq_of_isCoCartesianEdge (hM.2 _ hc)
    (hM'.2 _ hc) ((app_index hM _).trans (app_index hM' _).symm)
    ((key M).1.symm.trans
      (((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0) h :)).trans
      (key M').1))).trans (key M').2.symm))

theorem mem_congr {X Y : PropFam.{1}} (e : X = Y) {m : ℕ} {a : Fin m} (hX : m = X.card)
    (hY : m = Y.card) : X.mem (Fin.cast hX a) ↔ Y.mem (Fin.cast hY a) := by
  subst e
  rfl

/-- A member of the value at a family of unions of cubes is the value at that union. -/
theorem mem_app_cubesVertex_iff (hM : IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj M)
    {m : ℕ} (k : Fin m → ℕ) (a : Fin m) :
    ((M.app _ (cubesVertex k)).obj 0).mem (Fin.cast (card_app_cubesVertex hM k).symm a) ↔
      ((M.app _ (cubesVertex fun _ : Fin 1 => k a)).obj 0).any := by
  classical
  obtain ⟨N, f, hf, hN, hi, hc⟩ :=
    exists_isCoCartesianEdge_cubeFamilies.{1} (n := n) k (FinPtd.rho.{1} m a)
  obtain rfl : N = fun _ : Fin 1 => k a := funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hN]
    have : (Finset.univ.filter fun i => FinPtd.rho.{1} m a i = some (0 : Fin 1)) = {a} := by
      ext i
      simp [FinPtd.rho]
    rw [this, Finset.sum_singleton]
  have h1 : (cubeFamilies.{1} n : SSet.{1}).δ 1 ⟨_, hf⟩ = cubesVertex k :=
    Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ f)
  have h0 : (cubeFamilies.{1} n : SSet.{1}).δ 0 ⟨_, hf⟩ = cubesVertex fun _ : Fin 1 => k a :=
    Subtype.ext (FrOp.δ_zero_ofNerve_app_mk₁ f)
  have key := mem_iff_any_of_rho (hM.2 _ hc) a ((app_index hM _).trans
    ((FrOp.proj_app_edge f).trans (congrArg ComposableArrows.mk₁ hi)))
  have e1 : (M.app _ (cubesVertex k)).obj 0 = (M.app _ ⟨_, hf⟩).obj 0 :=
    (congrArg (fun v => (M.app _ v).obj 0) h1.symm).trans
      ((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0)
        (SSet.δ_naturality_apply M 1 ⟨_, hf⟩) :).trans rfl)
  have e0 : (M.app _ (cubesVertex fun _ : Fin 1 => k a)).obj 0 = (M.app _ ⟨_, hf⟩).obj 1 :=
    (congrArg (fun v => (M.app _ v).obj 0) h0.symm).trans
      ((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0)
        (SSet.δ_naturality_apply M 0 ⟨_, hf⟩) :).trans rfl)
  rw [e0, ← key ((congrArg PropFam.card e1).symm.trans (card_app_cubesVertex hM k))]
  exact mem_congr e1 _ _

theorem eq_of_mem_iff {X Y : PropFam.{1}} {m : ℕ} (hX : X.card = m) (hY : Y.card = m)
    (h : ∀ a : Fin m, X.mem (Fin.cast hX.symm a) ↔ Y.mem (Fin.cast hY.symm a)) : X = Y := by
  obtain ⟨⟨m₁, x⟩⟩ := X
  obtain ⟨⟨m₂, y⟩⟩ := Y
  obtain rfl : m₁ = m := hX
  obtain rfl : m₂ = m₁ := hY
  exact congrArg PropFam.of (funext fun a => propext (h a))

/-- An algebra in truth values is determined by its value at one cube. -/
theorem algebra_ext (hM : IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj M)
    (hM' : IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj M')
    (h : ((M.app _ (cubesVertex fun _ : Fin 1 => 1)).obj 0).any ↔
      ((M'.app _ (cubesVertex fun _ : Fin 1 => 1)).obj 0).any) : M = M' := by
  classical
  have hones : ∀ k : ℕ, M.app _ (cubesVertex fun _ : Fin k => 1) =
      M'.app _ (cubesVertex fun _ : Fin k => 1) := fun k =>
    ComposableArrows.ext₀ (eq_of_mem_iff (card_app_cubesVertex hM _) (card_app_cubesVertex hM' _)
      fun a => (mem_app_cubesVertex_iff hM _ a).trans
        (h.trans (mem_app_cubesVertex_iff hM' (fun _ : Fin k => 1) a).symm))
  have hsingle : ∀ k : ℕ, M.app _ (cubesVertex fun _ : Fin 1 => k) =
      M'.app _ (cubesVertex fun _ : Fin 1 => k) := fun k => by
    have e := app_cubesVertex_eq_of_map hM hM' _ (fun _ : Fin k => some (0 : Fin 1)) (hones k)
    have hk : (fun j : Fin 1 => ∑ i with (fun _ : Fin k => some (0 : Fin 1)) i = some j, 1) =
        fun _ => k := funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp
    rwa [hk] at e
  have hv : ∀ v, M.app _ v = M'.app _ v := fun v => by
    obtain ⟨X, hX⟩ : ∃ X : FrFam.{1} n, FrOp.vertex X = v.1 := ⟨_, FrOp.vertex_family v.1⟩
    have hcube := (vertex_mem_cubeFamilies_iff X).1 (hX ▸ v.2)
    obtain ⟨⟨m⟩, P⟩ := X
    choose k hk using hcube
    obtain rfl : v = cubesVertex k := Subtype.ext (hX.symm.trans (congrArg FrOp.vertex
      (congrArg FrFam.of (funext hk))))
    exact ComposableArrows.ext₀ (eq_of_mem_iff (card_app_cubesVertex hM _)
      (card_app_cubesVertex hM' _) fun a => (mem_app_cubesVertex_iff hM _ a).trans
        ((Iff.of_eq (congrArg (fun c : ComposableArrows PropFam.{1} 0 => (c.obj 0).any)
          (hsingle (k a)))).trans (mem_app_cubesVertex_iff hM' _ a).symm))
  ext m x
  refine PropFam.composableArrows_ext ((app_index hM x).trans (app_index hM' x).symm) fun i => ?_
  have key : ∀ F : (cubeFamilies.{1} n : SSet.{1}) ⟶ nerve PropFam.{1}, (F.app m x).obj i =
      (F.app _ ((cubeFamilies.{1} n : SSet.{1}).map
        (SimplexCategory.const ⦋0⦌ m.unop i).op x)).obj 0 := fun F => by
    rw [NatTrans.naturality_apply]
    rfl
  exact (key M).trans ((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0) (hv _) :).trans
    (key M').symm)

/-! ### Factorization homology in truth values -/

/-- The pairs of a family and a truth value to the truth values “`A` and contains a cube, or
`Q`”. -/
def withSummand (Q : Piece n → Prop) (hQ : ∀ ⦃M N : Piece n⦄, Emb1 M N → Q M → Q N) :
    FrOp.{1} n ⊗ (underlying PropFam.proj.{1} : SSet.{1}) ⟶ nerve PropFam.{1} where
  app m := ↾fun z =>
    let c := (FrOp.ofInvariant (fun M : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) M))
      fun _ _ e h => h.map e.comp).app m z.1
    let b := (FrOp.ofInvariant Q hQ).app m z.1
    ({ obj := fun i => PropFam.of fun a : Fin (c.obj i).card =>
          ((z.2.1.obj i).any ∧ (c.obj i).mem a) ∨ (b.obj i).mem a
       map := fun {i j} g => ⟨(c.map g).1, fun a a' ha h =>
          h.imp (fun h => ⟨PropFam.any_of_mem_fibre z.2.2 g h.1, (c.map g).2 a a' ha h.2⟩)
            ((b.map g).2 a a' ha)⟩
       map_id := fun i => Subtype.ext ((congrArg Subtype.val (c.map_id i) :))
       map_comp := fun g g' =>
         Subtype.ext ((congrArg Subtype.val (c.map_comp g g') :)) } :
      ComposableArrows PropFam.{1} m.unop.len)
  naturality m m' θ := by
    ext z
    refine PropFam.composableArrows_ext ?_ fun i => ?_
    · exact ((congrArg (· ⋙ PropFam.index) (NatTrans.naturality_apply
        (FrOp.ofInvariant (fun M : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) M))
          fun _ _ e h => h.map e.comp) θ z.1)) :)
    · rfl

theorem withSummand_comp_proj (Q : Piece n → Prop)
    (hQ : ∀ ⦃M N : Piece n⦄, Emb1 M N → Q M → Q N) :
    withSummand Q hQ ≫ PropFam.proj = fst _ _ ≫ FrOp.proj n :=
  rfl

theorem withSummand_at (Q : Piece n → Prop) (hQ : ∀ ⦃M N : Piece n⦄, Emb1 M N → Q M → Q N)
    (z : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌) :
    lift (𝟙 (FrOp.{1} n)) (SSet.const z) ≫ withSummand Q hQ =
      FrOp.ofInvariant
        (fun M => (PropFam.val z ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) M)) ∨ Q M)
        fun _ _ e h => h.imp (fun h => ⟨h.1, h.2.map e.comp⟩) (hQ e) := by
  ext m T
  exact PropFam.composableArrows_ext rfl fun i => rfl

/-- Two maps to truth values over one map to pointed finite sets with the same vertices agree. -/
theorem nerve_hom_ext {Z : SSet.{1}} {F F' : Z ⟶ nerve PropFam.{1}}
    (h : F ≫ PropFam.proj = F' ≫ PropFam.proj) (hv : ∀ v : Z _⦋0⦌, F.app _ v = F'.app _ v) :
    F = F' := by
  ext m x
  refine PropFam.composableArrows_ext (congrArg (fun φ => φ.app m x) h :) fun i => ?_
  have key : ∀ φ : Z ⟶ nerve PropFam.{1}, (φ.app m x).obj i =
      (φ.app _ (Z.map (SimplexCategory.const ⦋0⦌ m.unop i).op x)).obj 0 := fun φ => by
    rw [NatTrans.naturality_apply]
    rfl
  exact (key F).trans ((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0) (hv _) :).trans
    (key F').symm)

/-- The algebras in truth values. -/
abbrev Algebras (n : ℕ) : SSet.{1} := FunTensor (cubeFamilies.proj.{1} n) PropFam.proj.{1}

/-- The truth value of an algebra: its value at one cube. -/
def value (n : ℕ) : Algebras n ⟶ (underlying PropFam.proj.{1} : SSet.{1}) :=
  Subcomplex.lift (lift (SSet.const (cubesVertex fun _ : Fin 1 => 1)) (𝟙 _) ≫
    MonoidalClosed.uncurry (FunTensor (cubeFamilies.proj.{1} n) PropFam.proj).ι)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, uncurry_ι_comp, lift_fst_assoc]
      exact (const_comp _ _).trans (congrArg SSet.const (FrOp.proj_vertex _))))

theorem val_value (x : (Algebras n) _⦋0⦌) :
    PropFam.val ((value n).app _ x) ↔
      ((((homVertexEquiv _ _).symm x.1).app _ (cubesVertex fun _ : Fin 1 => 1)).obj 0).any := by
  refine Iff.of_eq (congrArg (fun c : ComposableArrows PropFam.{1} 0 => (c.obj 0).any) ?_ :)
  exact (InfinityCat.lift_const_comp_app_comm _ _ _).trans
    (congrArg (fun φ : (cubeFamilies.{1} n : SSet.{1}) ⟶ nerve PropFam.{1} => φ.app _ _)
      (InfinityCat.homVertexEquiv_symm_app
        (FunTensor (cubeFamilies.proj.{1} n) PropFam.proj).ι x).symm)

section Functor

variable (Q : Piece n → Prop) (hQ : ∀ ⦃M N : Piece n⦄, Emb1 M N → Q M → Q N)
  (hadd : ∀ ⦃X Y : FrFam.{1} n⦄ (f : X ⟶ Y),
    IsCoCartesianEdge (FrOp.proj.{1} n) ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) →
    ∀ j, Q (Y.piece j) → ∃ i, FrFam.Hom.index f i = some j ∧ Q (X.piece i))

/-- The algebra `A` to the functor “`A` and contains a cube, or `Q`”. -/
def functorWith : Algebras n ⟶ (FunTensor (FrOp.proj.{1} n) PropFam.proj : SSet.{1}) :=
  toFunTensor (FrOp.{1} n ◁ value n ≫ withSummand Q hQ)
    (by rw [Category.assoc, withSummand_comp_proj, whiskerLeft_fst_assoc]) fun x => by
    have e : lift (𝟙 (FrOp.{1} n)) (SSet.const x) ≫ FrOp.{1} n ◁ value n =
        lift (𝟙 _) (SSet.const ((value n).app _ x)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [const_comp]
    rw [← Category.assoc, e, withSummand_at]
    refine FrOp.isSymMonFunctor_ofInvariant _ _ fun X Y f hf j hj => ?_
    rcases hj with ⟨hA, hc⟩ | hq
    · obtain ⟨i, hi, hc'⟩ := FrOp.exists_index_of_isCoCartesianEdge_of_cube f hf j hc
      exact ⟨i, hi, Or.inl ⟨hA, hc'⟩⟩
    · obtain ⟨i, hi, hq'⟩ := hadd f hf j hq
      exact ⟨i, hi, Or.inr hq'⟩

theorem functorWith_vertex (x : (Algebras n) _⦋0⦌) :
    (homVertexEquiv _ _).symm ((functorWith Q hQ hadd).app _ x).1 =
      FrOp.ofInvariant (fun M =>
        (PropFam.val ((value n).app _ x) ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) M)) ∨ Q M)
        fun _ _ e h => h.imp (fun h => ⟨h.1, h.2.map e.comp⟩) (hQ e) := by
  refine (InfinityCat.homVertexEquiv_symm_app _ x).trans ?_
  rw [MonoidalClosed.uncurry_curry, ← withSummand_at Q hQ, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [const_comp]

/-- With a summand false on the unions of cubes, the restriction is the algebra. -/
theorem functorWith_comp_restriction (hQc : ∀ k : ℕ, ¬ Q (Sum.inl k))
    {res : (FunTensor (FrOp.proj.{1} n) PropFam.proj : SSet.{1}) ⟶ Algebras n}
    (hres : res ≫ (FunTensor _ _).ι =
      (FunTensor _ _).ι ≫ (MonoidalClosed.pre (cubeFamilies.{1} n).ι).app _) :
    functorWith Q hQ hadd ≫ res = 𝟙 _ := by
  refine (cancel_mono (FunTensor (cubeFamilies.proj.{1} n) PropFam.proj).ι).1
    (MonoidalClosed.uncurry_injective (nerve_hom_ext ?_ fun w => ?_))
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, Category.assoc,
      Category.assoc, uncurry_ι_comp, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
  · have key : ∀ φ : Algebras n ⟶ (ihom (cubeFamilies.{1} n : SSet.{1})).obj (nerve PropFam.{1}),
        (MonoidalClosed.uncurry φ).app _ w = ((homVertexEquiv _ _).symm (φ.app _ w.2)).app _ w.1 :=
      fun φ => by
        rw [InfinityCat.homVertexEquiv_symm_app]
        exact congrArg ((MonoidalClosed.uncurry φ).app _)
          (Prod.ext rfl (InfinityCat.const_app_vertex w.2 w.1).symm)
    rw [key, key]
    refine congrArg (fun M => M.app _ w.1) (algebra_ext (isSymMonFunctor_of_vertex _)
      (isSymMonFunctor_of_vertex _) ?_)
    change ((((homVertexEquiv _ _).symm (res.app _ ((functorWith Q hQ hadd).app _ w.2)).1).app _
      (cubesVertex fun _ : Fin 1 => 1)).obj 0).any ↔
        ((((homVertexEquiv _ _).symm w.2.1).app _ (cubesVertex fun _ : Fin 1 => 1)).obj 0).any
    rw [restriction_vertex hres, functorWith_vertex, ← val_value]
    exact ⟨fun ⟨_, h⟩ => h.elim And.left fun hq => (hQc 1 hq).elim,
      fun h => ⟨(0 : Fin 1), Or.inl ⟨h, ⟨Emb1.id _⟩⟩⟩⟩

/-- The condition on the values: what holds at a manifold holds at some union of cubes in it. -/
theorem functorWith_values_iff :
    (∀ A, ∀ (F : FrOp.{1} n ⟶ nerve PropFam.{1}) (hF : F ≫ PropFam.proj = FrOp.proj n),
      homVertexEquiv _ _ F = ((functorWith Q hQ hadd).app _ A).1 →
        IsChiralHomologyFunctor PropFam.proj ((cubeFamilies n).ι ≫ F) (underlyingMap F hF)) ↔
      ∀ (A : (Algebras n) _⦋0⦌) (G : FramedManifold n),
        let P := fun M : Piece n =>
          (PropFam.val ((value n).app _ A) ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) M)) ∨ Q M
        P (Sum.inr G) → ∃ l : ℕ, Nonempty (Emb1 (Sum.inl l : Piece n) (Sum.inr G)) ∧
          P (Sum.inl l) := by
  constructor
  · intro h A G P hP
    have hA := h A _ (FrOp.ofInvariant_comp_proj _ _)
      (((homVertexEquiv _ _).eq_symm_apply).1 (functorWith_vertex Q hQ hadd A).symm)
    obtain ⟨_, ⟨l, rfl⟩, he, hl⟩ :=
      (FrOp.exists_isColimitCocone_preimage_ofInvariant_iff _ _ (CubeUnions n) _
        FrOp.vertex_single_mem_cubeUnions_iff (Sum.inr G)
        (IsChiralHomology.pieceVertex (Sum.inr G)) rfl).1
          (((isChiralHomologyFunctor_underlyingMap_iff _).1 hA).2.2 G) hP
    exact ⟨l, he, hl⟩
  · intro h A F hF hFA
    obtain rfl := (((homVertexEquiv _ _).eq_symm_apply).2 hFA).trans
      (functorWith_vertex Q hQ hadd A)
    refine (isChiralHomologyFunctor_underlyingMap_iff _).2
      ⟨PropFam.isSymmetricMonoidal_proj, ?_, fun G => ?_⟩
    · have hs := isSymMonFunctor_of_vertex ((functorWith Q hQ hadd).app _ A)
      rw [functorWith_vertex] at hs
      exact isSymMonFunctor_restrict hs
    · refine (FrOp.exists_isColimitCocone_preimage_ofInvariant_iff _ _ (CubeUnions n) _
        FrOp.vertex_single_mem_cubeUnions_iff (Sum.inr G)
        (IsChiralHomology.pieceVertex (Sum.inr G)) rfl).2 fun hP => ?_
      obtain ⟨l, he, hl⟩ := h A G hP
      exact ⟨_, ⟨l, rfl⟩, he, hl⟩

end Functor

/-- The functor of the algebras in truth values: `A` to `M ↦ A ∧ (M contains a cube)`. -/
def truthFunctor (n : ℕ) : Algebras n ⟶ (FunTensor (FrOp.proj.{1} n) PropFam.proj : SSet.{1}) :=
  functorWith (fun _ => False) (fun _ _ _ h => h) fun _ _ _ _ _ h => h.elim

/-- The members of two chains of families with one chain of pointed maps correspond along their
maps. -/
theorem exists_map_eq_some {X X' Y Y' : PropFam.{1}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (hX : X.card = X'.card) (hY : Y.card = Y'.card) (hf : HEq f.1 f'.1) {a : Fin X.card}
    {b : Fin Y.card} (hab : f.1 a = some b) {a' : Fin X'.card} (ha : (a' : ℕ) = a) :
    ∃ b' : Fin Y'.card, (b' : ℕ) = b ∧ f'.1 a' = some b' := by
  obtain ⟨⟨m, x⟩⟩ := X
  obtain ⟨⟨m', x'⟩⟩ := X'
  obtain ⟨⟨l, y⟩⟩ := Y
  obtain ⟨⟨l', y'⟩⟩ := Y'
  obtain rfl : m = m' := hX
  obtain rfl : l = l' := hY
  obtain rfl : a' = a := Fin.ext ha
  exact ⟨b, rfl, (congrFun (eq_of_heq hf) _).symm.trans hab⟩

/-- The property “`Y` has the member of number `a`, and it holds” of a family `Y`. -/
def memAt (Y : PropFam.{1}) (a : ℕ) : Prop :=
  ∃ b : Fin Y.card, (b : ℕ) = a ∧ Y.mem b

section Between

variable {Z : SSet.{1}} (F₀ F₁ : Z ⟶ nerve PropFam.{1}) (t : Z ⟶ Δ[1])

/-- The family `X` at the time `0`, the members of `Y` of the same numbers at the time `1`. -/
def pick (X Y : PropFam.{1}) (k : Fin 2) : PropFam.{1} :=
  PropFam.of fun a : Fin X.card => (k = 0 ∧ X.mem a) ∨ (k = 1 ∧ memAt Y a)

variable (hp : F₀ ≫ PropFam.proj = F₁ ≫ PropFam.proj)
  (hle : ∀ (v : Z _⦋0⦌) (a : Fin ((F₀.app _ v).obj 0).card),
    ((F₀.app _ v).obj 0).mem a → memAt ((F₁.app _ v).obj 0) a)

include hle in
theorem memAt_of_mem {m : SimplexCategoryᵒᵖ} (x : Z.obj m) (i : Fin (m.unop.len + 1))
    (a : Fin ((F₀.app m x).obj i).card) (h : ((F₀.app m x).obj i).mem a) :
    memAt ((F₁.app m x).obj i) a := by
  have key : ∀ φ : Z ⟶ nerve PropFam.{1}, (φ.app m x).obj i =
      (φ.app _ (Z.map (SimplexCategory.const ⦋0⦌ m.unop i).op x)).obj 0 := fun φ => by
    rw [NatTrans.naturality_apply]
    rfl
  have := hle (Z.map (SimplexCategory.const ⦋0⦌ m.unop i).op x)
  rw [← key F₀, ← key F₁] at this
  exact this a h

/-- The map that is `F₀` at the time `0` and `F₁` at the time `1`, for `F₀` below `F₁`. -/
def between : Z ⟶ nerve PropFam.{1} where
  app m := ↾fun x =>
    ({ obj := fun i =>
         pick ((F₀.app m x).obj i) ((F₁.app m x).obj i) (stdSimplex.objEquiv (t.app m x) i)
       map := fun {i j} g => ⟨((F₀.app m x).map g).1, fun a b hab h => by
          have hpi : (F₀.app m x) ⋙ PropFam.index = (F₁.app m x) ⋙ PropFam.index :=
            congrArg (fun φ => φ.app m x) hp
          have hmem : ((F₀.app m x).obj i).mem a → ((F₀.app m x).obj j).mem b :=
            ((F₀.app m x).map g).2 a b hab
          have hmem₁ : memAt ((F₁.app m x).obj i) a → memAt ((F₁.app m x).obj j) b := by
            rintro ⟨a', ha, h'⟩
            obtain ⟨b', hb, hab'⟩ := exists_map_eq_some ((F₀.app m x).map g) ((F₁.app m x).map g)
              (congrArg ULift.down (Functor.congr_obj hpi i))
              (congrArg ULift.down (Functor.congr_obj hpi j))
              (congr_arg_heq (fun T : ComposableArrows FinPtd.{1} m.unop.len => T.map g) hpi)
              hab ha
            exact ⟨b', hb, ((F₁.app m x).map g).2 a' b' hab' h'⟩
          have hmon : stdSimplex.objEquiv (t.app m x) i ≤ stdSimplex.objEquiv (t.app m x) j :=
            (stdSimplex.objEquiv (t.app m x)).toOrderHom.monotone (leOfHom g)
          rcases Fin.exists_fin_two.1 ⟨stdSimplex.objEquiv (t.app m x) j, rfl⟩ with hj | hj
          · rcases h with ⟨-, h⟩ | ⟨hi, -⟩
            · exact Or.inl ⟨hj, hmem h⟩
            · rw [hi, hj] at hmon
              exact absurd hmon (by decide)
          · exact Or.inr ⟨hj, hmem₁ (h.elim
              (fun h => memAt_of_mem F₀ F₁ hle x i a h.2) And.right)⟩⟩
       map_id := fun i => Subtype.ext (congrArg Subtype.val ((F₀.app m x).map_id i) :)
       map_comp := fun g g' =>
         Subtype.ext (congrArg Subtype.val ((F₀.app m x).map_comp g g') :) } :
      ComposableArrows PropFam.{1} m.unop.len)
  naturality m m' θ := by
    ext x
    refine PropFam.composableArrows_ext ?_ fun i => ?_
    · exact (congrArg (· ⋙ PropFam.index) (NatTrans.naturality_apply F₀ θ x) :)
    · change pick ((F₀.app m' (Z.map θ x)).obj i) ((F₁.app m' (Z.map θ x)).obj i)
          (stdSimplex.objEquiv (t.app m' (Z.map θ x)) i) = _
      rw [NatTrans.naturality_apply F₀, NatTrans.naturality_apply F₁, NatTrans.naturality_apply t]
      rfl

theorem between_comp_proj : between F₀ F₁ t hp hle ≫ PropFam.proj = F₀ ≫ PropFam.proj :=
  rfl

theorem between_of_zero (v : Z _⦋0⦌) (hv : stdSimplex.obj₀Equiv (t.app _ v) = 0) :
    (between F₀ F₁ t hp hle).app _ v = F₀.app _ v := by
  refine ComposableArrows.ext₀ (eq_of_mem_iff rfl rfl fun a => ?_)
  exact ⟨fun h => h.elim And.right fun h => absurd (hv.symm.trans h.1) (by decide),
    fun h => Or.inl ⟨hv, h⟩⟩

theorem between_of_one (v : Z _⦋0⦌) (hv : stdSimplex.obj₀Equiv (t.app _ v) = 1) :
    (between F₀ F₁ t hp hle).app _ v = F₁.app _ v := by
  have hc : ((F₁.app _ v).obj 0).card = ((F₀.app _ v).obj 0).card :=
    (congrArg ULift.down
      (Functor.congr_obj (congrArg (fun φ => φ.app _ v) hp :) (0 : Fin 1))).symm
  refine ComposableArrows.ext₀ (eq_of_mem_iff rfl hc fun a => ⟨fun h => ?_, fun h => Or.inr
    ⟨hv, _, rfl, h⟩⟩)
  rcases h with h | ⟨-, b, hb, h⟩
  · exact absurd (hv.symm.trans h.1) (by decide)
  · rwa [show b = Fin.cast hc.symm a from Fin.ext hb] at h

end Between

/-- Maps to symmetric monoidal functors in truth values are determined by the vertices. -/
theorem funTensor_hom_ext {X : SSet.{1}} {C : SSet.{1}} {p : C ⟶ NFin.{1}}
    {φ ψ : X ⟶ (FunTensor p PropFam.proj.{1} : SSet.{1})} (h : ∀ x : X _⦋0⦌, φ.app _ x = ψ.app _ x) :
    φ = ψ := by
  refine (cancel_mono (FunTensor p PropFam.proj).ι).1
    (MonoidalClosed.uncurry_injective (nerve_hom_ext ?_ fun w => ?_))
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, Category.assoc,
      Category.assoc, uncurry_ι_comp, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
  · have key : ∀ χ : X ⟶ (ihom C).obj (nerve PropFam.{1}),
        (MonoidalClosed.uncurry χ).app _ w = ((homVertexEquiv _ _).symm (χ.app _ w.2)).app _ w.1 :=
      fun χ => by
        rw [InfinityCat.homVertexEquiv_symm_app]
        exact congrArg ((MonoidalClosed.uncurry χ).app _)
          (Prod.ext rfl (InfinityCat.const_app_vertex w.2 w.1).symm)
    rw [key, key]
    exact congrArg (fun z : (FunTensor p PropFam.proj.{1} : SSet.{1}) _⦋0⦌ =>
      ((homVertexEquiv _ _).symm z.1).app _ w.1) (h w.2)

/-- The framed manifolds' algebras in truth values. -/
abbrev Theories (n : ℕ) : SSet.{1} := FunTensor (FrOp.proj.{1} n) PropFam.proj.{1}

theorem eval_vertex {X : SSet.{1}} (φ : X ⟶ Theories n) (w : (FrOp.{1} n ⊗ X) _⦋0⦌) :
    (MonoidalClosed.uncurry (φ ≫ (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι)).app _ w =
      ((homVertexEquiv _ _).symm (φ.app _ w.2).1).app _ w.1 := by
  refine Eq.trans ?_ (congrArg (fun F => F.app _ w.1)
    (InfinityCat.homVertexEquiv_symm_app (φ ≫ (FunTensor _ _).ι) w.2)).symm
  exact congrArg ((MonoidalClosed.uncurry (φ ≫ (FunTensor _ _).ι)).app _)
    (Prod.ext rfl (InfinityCat.const_app_vertex w.2 w.1).symm)

/-- The functor of the restriction of a theory is below the theory: a manifold that contains a
cube has whatever the cube has. -/
theorem memAt_of_mem_truthFunctor {res : Theories n ⟶ Algebras n}
    (hres : res ≫ (FunTensor _ _).ι =
      (FunTensor _ _).ι ≫ (MonoidalClosed.pre (cubeFamilies.{1} n).ι).app _) (M : (Theories n) _⦋0⦌) (v : (FrOp.{1} n) _⦋0⦌)
    (a : Fin ((((homVertexEquiv _ _).symm
      ((truthFunctor n).app _ (res.app _ M)).1).app _ v).obj 0).card)
    (h : ((((homVertexEquiv _ _).symm
      ((truthFunctor n).app _ (res.app _ M)).1).app _ v).obj 0).mem a) :
    memAt ((((homVertexEquiv _ _).symm M.1).app _ v).obj 0) a := by
  classical
  obtain ⟨X, rfl⟩ : ∃ X, FrOp.vertex X = v := ⟨_, FrOp.vertex_family v⟩
  have he : (((homVertexEquiv _ _).symm ((truthFunctor n).app _ (res.app _ M)).1).app _
      (FrOp.vertex X)).obj 0 = PropFam.of fun i =>
        (PropFam.val ((value n).app _ (res.app _ M)) ∧
          Nonempty (Emb1 (Sum.inl 1 : Piece n) (X.piece i))) ∨ False := by
    rw [truthFunctor, functorWith_vertex, FrOp.ofInvariant_app_vertex]
    rfl
  obtain ⟨i, hi, hA, ⟨e⟩⟩ : ∃ i : Fin X.card, (i : ℕ) = a ∧
      PropFam.val ((value n).app _ (res.app _ M)) ∧
        Nonempty (Emb1 (Sum.inl 1 : Piece n) (X.piece i)) := by
    obtain ⟨b, hb, hb'⟩ : memAt (PropFam.of fun i =>
        (PropFam.val ((value n).app _ (res.app _ M)) ∧
          Nonempty (Emb1 (Sum.inl 1 : Piece n) (X.piece i))) ∨ False) a :=
      he ▸ ⟨a, rfl, h⟩
    exact ⟨b, hb, hb'.resolve_right id⟩
  rw [val_value, restriction_vertex hres] at hA
  obtain ⟨c, hc⟩ := hA
  obtain ⟨f, hf, -⟩ := FrFam.exists_hom_of_emb (X := FrFam.of fun _ : Fin 1 => (Sum.inl 1 : Piece n))
    (Y := X) (fun _ => some i) (fun _ j hj => Option.some_injective _ hj ▸ e)
    fun k k' _ _ _ hne => absurd (Subsingleton.elim (α := Fin 1) k k') hne
  let F : FrOp.{1} n ⟶ nerve PropFam.{1} := (homVertexEquiv _ _).symm M.1
  let E := F.app _ ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  have hE : E ⋙ PropFam.index = ComposableArrows.mk₁ ((FrFam.indexFunctor n).map f) :=
    (congrArg (fun φ => φ.app _ ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
      (isSymMonFunctor_of_vertex M).1 :).trans (FrOp.proj_app_edge f)
  have e0 : (F.app _ (FrOp.vertex (FrFam.of fun _ : Fin 1 => (Sum.inl 1 : Piece n)))).obj 0 =
      E.obj 0 :=
    (congrArg (fun v => (F.app _ v).obj 0) (FrOp.δ_one_ofNerve_app_mk₁ f).symm).trans
      ((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0)
        (SSet.δ_naturality_apply F 1 _) :).trans rfl)
  have e1 : (F.app _ (FrOp.vertex X)).obj 0 = E.obj 1 :=
    (congrArg (fun v => (F.app _ v).obj 0) (FrOp.δ_zero_ofNerve_app_mk₁ f).symm).trans
      ((congrArg (fun c : ComposableArrows PropFam.{1} 0 => c.obj 0)
        (SSet.δ_naturality_apply F 0 _) :).trans rfl)
  have hc' : memAt (E.obj 0) c := e0 ▸ ⟨c, rfl, hc⟩
  obtain ⟨a₀, ha₀, hm⟩ := hc'
  obtain ⟨b₁, hb₁, hab⟩ := exists_map_eq_some
    (X := PropFam.of fun _ : Fin 1 => True) (Y := PropFam.of fun _ : Fin X.card => True)
    ⟨FrFam.Hom.index f, fun _ _ _ _ => trivial⟩ (E.map (homOfLE (Fin.zero_le (1 : Fin 2))))
    (congrArg ULift.down (Functor.congr_obj hE (0 : Fin 2))).symm
    (congrArg ULift.down (Functor.congr_obj hE (1 : Fin 2))).symm
    (congr_arg_heq (fun T : ComposableArrows FinPtd.{1} 1 =>
      T.map (homOfLE (Fin.zero_le (1 : Fin 2)))) hE.symm)
    (a := (0 : Fin 1)) (congrFun hf 0) (a' := a₀) (by
      have h1 : (E.obj 0).card = 1 := congrArg ULift.down (Functor.congr_obj hE (0 : Fin 2))
      exact Nat.lt_one_iff.1 (lt_of_lt_of_eq a₀.isLt h1))
  have hm' : memAt ((F.app _ (FrOp.vertex X)).obj 0) i := e1 ▸
    (⟨b₁, hb₁, (E.map (homOfLE (Fin.zero_le (1 : Fin 2)))).2 _ _ hab hm⟩ :
      memAt (E.obj 1) i)
  exact hi ▸ hm'


/-- The vertex of the unit algebra of truth values. -/
abbrev falseVertex (n : ℕ) :
    (FunTensor (cubeFamilies.proj.{1} n) PropFam.proj.{1} : SSet.{1}) _⦋0⦌ :=
  ⟨_, vertex_mem_funTensor _ _
    isSymMonFunctor_cubeFamilies_false⟩
/-- The vertex of the algebra with the value `True`. -/
abbrev trueVertex (n : ℕ) :
    (FunTensor (cubeFamilies.proj.{1} n) PropFam.proj.{1} : SSet.{1}) _⦋0⦌ :=
  ⟨_, vertex_mem_funTensor _ _
    isSymMonFunctor_cubeFamilies_cube⟩

theorem val_trueVertex : PropFam.val ((value n).app _ (trueVertex n)) := by
  rw [val_value, Equiv.symm_apply_apply]
  exact ⟨(0 : Fin 1), ⟨Emb1.id _⟩⟩

/-- The truth value at one manifold, as a functor of the theory. -/
def valueAt (M : Piece n) : Theories n ⟶ (underlying PropFam.proj.{1} : SSet.{1}) :=
  Subcomplex.lift (lift (SSet.const (FrOp.vertex (FrFam.single M))) (𝟙 _) ≫
    MonoidalClosed.uncurry (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, uncurry_ι_comp, lift_fst_assoc]
      exact (const_comp _ _).trans (congrArg SSet.const (FrOp.proj_vertex _))))

/-- The truth value of a functor of framed manifolds at one manifold. -/
def anyAt (T : (Theories n) _⦋0⦌) (M : Piece n) : Prop :=
  ((((homVertexEquiv _ _).symm T.1).app _ (FrOp.vertex (FrFam.single M))).obj 0).any

theorem val_valueAt (M : Piece n) (T : (Theories n) _⦋0⦌) :
    PropFam.val ((valueAt M).app _ T) ↔ anyAt T M := by
  refine Iff.of_eq (congrArg (fun c : ComposableArrows PropFam.{1} 0 => (c.obj 0).any) ?_ :)
  exact (InfinityCat.lift_const_comp_app_comm _ _ _).trans
    (congrArg (fun φ : FrOp.{1} n ⟶ nerve PropFam.{1} => φ.app _ _)
      (InfinityCat.homVertexEquiv_symm_app
        (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι T).symm)

/-- Along a natural transformation of maps to truth values the truth can only grow. -/
theorem val_of_transformation {X : SSet.{1}}
    (G : X ⊗ Δ[1] ⟶ (underlying PropFam.proj.{1} : SSet.{1})) (x : X _⦋0⦌)
    (h : PropFam.val ((ι₀ ≫ G).app _ x)) : PropFam.val ((ι₁ ≫ G).app _ x) := by
  let w : (X ⊗ Δ[1] : SSet.{1}) _⦋1⦌ := (X.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))
  have h0 : (X ⊗ Δ[1] : SSet.{1}).δ 1 w = (ι₀ : X ⟶ X ⊗ Δ[1]).app _ x :=
    Prod.ext (δ_comp_σ_succ_apply 0 x) (stdSimplex.obj₀Equiv.injective rfl)
  have h1 : (X ⊗ Δ[1] : SSet.{1}).δ 0 w = (ι₁ : X ⟶ X ⊗ Δ[1]).app _ x :=
    Prod.ext (δ_comp_σ_self_apply 0 x) (stdSimplex.obj₀Equiv.injective rfl)
  change PropFam.val (G.app _ ((ι₁ : X ⟶ X ⊗ Δ[1]).app _ x))
  replace h : PropFam.val (G.app _ ((ι₀ : X ⟶ X ⊗ Δ[1]).app _ x)) := h
  rw [← h1, δ_naturality_apply]
  rw [← h0, δ_naturality_apply] at h
  exact PropFam.any_of_mem_fibre (G.app _ w).2 (homOfLE (Fin.zero_le (1 : Fin 2))) h

/-- Along a natural transformation truth values can only grow. -/
theorem any_of_transformation {X : SSet.{1}} (φ : X ⊗ Δ[1] ⟶ Theories n) (x : X _⦋0⦌)
    (M : Piece n) (h : anyAt ((ι₀ ≫ φ).app _ x) M) : anyAt ((ι₁ ≫ φ).app _ x) M :=
  (val_valueAt M _).1 (val_of_transformation (φ ≫ valueAt M) x ((val_valueAt M _).2 h))

end ChainFactorization.TruthValueTheories

end
