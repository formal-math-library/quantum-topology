/-
Only the multiples `1` and `-1` of a chain endomorphism of the cube of the triangle are
homotopic to the identity.
-/
import Canon.Lemmas.BarNatan.CubeEntries
import Canon.Lemmas.BarNatan.GradedReidemeisterThree
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.SlotAdditive

/-!
# Units of the cube of the triangle

If an integer multiple `n • β` of a chain endomorphism of the formal complex of a commutative
cube is homotopic to the identity, then at a vertex `s₀` without incoming edges the identity
of the vertex is `n` times an endomorphism minus a sum of morphisms that factor through the
edges out of `s₀` (`BarNatan.exists_zsmul_eq_sum_add_id_of_homotopy`).  In `BarNatan.Cob3l k`
such an identity forces `n = 1` or `n = -1` as soon as the disk can be closed up by a planar
arc diagram so that the closed-up edge maps kill one basis vector under Khovanov's topological
field theory (`BarNatan.Cob3l.eq_one_or_neg_one_of_zsmul_eq_sum_add_id`).  The same holds at a
vertex without outgoing edges, for edge maps whose closures miss one basis vector
(`BarNatan.exists_zsmul_eq_sum_comp_cubeEdge_add_id_of_homotopy`,
`BarNatan.Cob3l.eq_one_or_neg_one_of_zsmul_eq_sum_comp_add_id`).

For the triangle of the third Reidemeister move this is applied at the lowest or at the
highest smoothing, according to the heights of the strands: closed up by the arcs of its own
model, that smoothing has three circles and each of its three neighbours has two, so that the
edge maps out of the lowest smoothing kill the state of the three circles marked `v₋`, and the
edge maps into the highest smoothing miss the state of the three circles marked `v₊`
(`BarNatan.eq_one_or_neg_one_of_homotopy_triangle`).
-/

open CategoryTheory

namespace BarNatan

universe v u

section CubeUnit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type u} [Category.{v} C] [Preadditive C]

/-- **The identity of a lowest vertex, from a homotopy.**  If `n` times a chain endomorphism
`β` of the formal complex of a commutative cube is homotopic to the identity, then at a vertex
`s₀` without incoming edges, `n` times an endomorphism of the vertex is the identity plus a
sum of morphisms that factor through the signed edge maps out of `s₀`. -/
theorem exists_zsmul_eq_sum_add_id_of_homotopy {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) (n : ℤ)
    (β : cubeComplex e he lo so shift ⟶ cubeComplex e he lo so shift)
    (H : Homotopy (n • β) (𝟙 _)) (s₀ : ι → Bool) (h₀ : ∀ s, ¬ IsCubeEdge s s₀) :
    ∃ (b : X s₀ ⟶ X s₀) (k : ∀ s, X s ⟶ X s₀),
      n • b = ∑ s, cubeEdge e lo s₀ s ≫ k s + 𝟙 (X s₀) := by
  obtain ⟨m, hm⟩ := exists_cubeMatrix_eq so shift so shift (fun j => j) fun j => β.f j
  obtain ⟨k, hk⟩ := exists_cubeMatrix_eq so shift so shift (fun j => j - 1)
    fun j => H.hom j (j - 1)
  have hs : s₀ ∈ cubeLayer ι shift ((cubeHeight s₀ : ℤ) - shift) := by
    rw [mem_cubeLayer_iff, sub_add_cancel]
  have h := entry_eq_of_homotopy H (fun s t => n • m s t) (cubeDelta X) k
    ((cubeHeight s₀ : ℤ) - shift)
    ((congrArg (n • ·) (hm _)).trans (cubeMatrix_zsmul n m so shift _ so shift _))
    (cubeMatrix_cubeDelta X so shift _).symm hk hs hs
  have hz : ∑ t', k s₀ t' ≫ cubeEdge e lo t' s₀ = 0 :=
    Finset.sum_eq_zero fun t' _ => by rw [cubeEdge_eq_zero e lo (h₀ t'), Limits.comp_zero]
  rw [hz, add_zero, cubeDelta_self] at h
  exact ⟨m s₀ s₀, fun s => k s s₀, h⟩

/-- **The identity of a highest vertex, from a homotopy.**  If `n` times a chain endomorphism
`β` of the formal complex of a commutative cube is homotopic to the identity, then at a vertex
`s₁` without outgoing edges, `n` times an endomorphism of the vertex is the identity plus a
sum of morphisms that factor through the signed edge maps into `s₁`. -/
theorem exists_zsmul_eq_sum_comp_cubeEdge_add_id_of_homotopy {X : (ι → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift : ℤ) (n : ℤ)
    (β : cubeComplex e he lo so shift ⟶ cubeComplex e he lo so shift)
    (H : Homotopy (n • β) (𝟙 _)) (s₁ : ι → Bool) (h₁ : ∀ s, ¬ IsCubeEdge s₁ s) :
    ∃ (b : X s₁ ⟶ X s₁) (k : ∀ s, X s₁ ⟶ X s),
      n • b = ∑ s, k s ≫ cubeEdge e lo s s₁ + 𝟙 (X s₁) := by
  obtain ⟨m, hm⟩ := exists_cubeMatrix_eq so shift so shift (fun j => j) fun j => β.f j
  obtain ⟨k, hk⟩ := exists_cubeMatrix_eq so shift so shift (fun j => j - 1)
    fun j => H.hom j (j - 1)
  have hs : s₁ ∈ cubeLayer ι shift ((cubeHeight s₁ : ℤ) - shift) := by
    rw [mem_cubeLayer_iff, sub_add_cancel]
  have h := entry_eq_of_homotopy H (fun s t => n • m s t) (cubeDelta X) k
    ((cubeHeight s₁ : ℤ) - shift)
    ((congrArg (n • ·) (hm _)).trans (cubeMatrix_zsmul n m so shift _ so shift _))
    (cubeMatrix_cubeDelta X so shift _).symm hk hs hs
  have hz : ∑ s', cubeEdge e lo s₁ s' ≫ k s' s₁ = 0 :=
    Finset.sum_eq_zero fun s' _ => by rw [cubeEdge_eq_zero e lo (h₁ s'), Limits.zero_comp]
  rw [hz, zero_add, cubeDelta_self] at h
  exact ⟨m s₁ s₁, fun s => k s₁ s, h⟩

end CubeUnit

section OneHole

variable {k k' : ℕ}

/-- The operation of a planar arc diagram with one hole sends a sum of two morphisms to the
sum of their images. -/
theorem ArcDiagram.coblOp_map_const_add (D : ArcDiagram (Fin 1) (fun _ => k) k')
    (hD : D.IsDrawable) {P P' : Cob3l k} (x y : P ⟶ P') :
    (D.coblOp hD).map (X := fun _ => P) (Y := fun _ => P') (fun _ => x + y) =
      (D.coblOp hD).map (X := fun _ => P) (Y := fun _ => P') (fun _ => x) +
        (D.coblOp hD).map (X := fun _ => P) (Y := fun _ => P') (fun _ => y) := by
  have h := D.isSlotAdditive_coblOp hD (fun _ => P) (fun _ => P') (fun _ => 0) 0 x y
  rw [Function.update_eq_const_of_subsingleton, Function.update_eq_const_of_subsingleton,
    Function.update_eq_const_of_subsingleton] at h
  exact h

/-- The operation of a planar arc diagram with one hole sends a finite sum of morphisms to the
sum of their images. -/
theorem ArcDiagram.coblOp_map_const_sum (D : ArcDiagram (Fin 1) (fun _ => k) k')
    (hD : D.IsDrawable) {P P' : Cob3l k} {α : Type} (t : Finset α) (x : α → (P ⟶ P')) :
    (D.coblOp hD).map (X := fun _ => P) (Y := fun _ => P') (fun _ => ∑ a ∈ t, x a) =
      ∑ a ∈ t, (D.coblOp hD).map (X := fun _ => P) (Y := fun _ => P') (fun _ => x a) := by
  have h := (D.isSlotAdditive_coblOp hD).map_update_sum (X := fun _ => P) (Y := fun _ => P')
    (fun _ => 0) 0 t x
  simp only [Function.update_eq_const_of_subsingleton] at h
  exact h

/-- The operation of a planar arc diagram with one hole sends an integer multiple of a
morphism to the multiple of its image. -/
theorem ArcDiagram.coblOp_map_const_zsmul (D : ArcDiagram (Fin 1) (fun _ => k) k')
    (hD : D.IsDrawable) {P P' : Cob3l k} (n : ℤ) (x : P ⟶ P') :
    (D.coblOp hD).map (X := fun _ => P) (Y := fun _ => P') (fun _ => n • x) =
      n • (D.coblOp hD).map (X := fun _ => P) (Y := fun _ => P') (fun _ => x) := by
  have h := (D.isSlotAdditive_coblOp hD).map_update_zsmul (X := fun _ => P) (Y := fun _ => P')
    (fun _ => 0) 0 n x
  rw [Function.update_eq_const_of_subsingleton, Function.update_eq_const_of_subsingleton] at h
  exact h

end OneHole

/-- **Only the multiples `1` and `-1` of an endomorphism of a smoothing can be the identity
plus morphisms through maps that die after closing up.**  Let the disk be closed up by a
planar arc diagram `D`, and let `f a` be morphisms out of the smoothing `O` whose closures
send the basis vector of a state `S` of the closure of `O` to zero under Khovanov's
topological field theory.  If `n • b = ∑ a, f a ≫ g a + 𝟙`, then `n` is `1` or `-1`. -/
theorem Cob3l.eq_one_or_neg_one_of_zsmul_eq_sum_add_id {k : ℕ}
    (D : ArcDiagram (Fin 1) (fun _ => k) 0) (hD : D.IsDrawable) {O : Smoothing k} {α : Type}
    [Fintype α] (O' : α → Smoothing k) (f : ∀ a, Cob3l.of O ⟶ Cob3l.of (O' a))
    (g : ∀ a, Cob3l.of (O' a) ⟶ Cob3l.of O) (S : Finset (D.smoothing fun _ => O).Loop)
    (hf : ∀ a, (khovanovFunctor.map ((D.coblOp hD).map (X := fun _ => Cob3l.of O)
      (Y := fun _ => Cob3l.of (O' a)) fun _ => f a)).hom (Pi.single S 1) = 0)
    {n : ℤ} {b : Cob3l.of O ⟶ Cob3l.of O} (h : n • b = ∑ a, f a ≫ g a + 𝟙 (Cob3l.of O)) :
    n = 1 ∨ n = -1 := by
  -- close up the identity by the arc diagram
  have h1 : n • (D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of O)
      (fun _ => b) =
      ∑ a, (D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of (O' a))
          (fun _ => f a) ≫
        (D.coblOp hD).map (X := fun _ => Cob3l.of (O' a)) (Y := fun _ => Cob3l.of O)
          (fun _ => g a) + 𝟙 _ := by
    rw [← D.coblOp_map_const_zsmul hD, h, D.coblOp_map_const_add hD, D.coblOp_map_const_sum hD]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ((D.coblOp hD).map_id _)
    exact (D.coblOp hD).map_comp (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of (O' a))
      (Z := fun _ => Cob3l.of O) (fun _ => f a) (fun _ => g a)
  -- apply Khovanov's topological field theory and read the coefficient of the state `S`
  have h2 := congrArg khovanovFunctor.map h1
  rw [Functor.map_zsmul, Functor.map_add, Functor.map_sum, khovanovFunctor.map_id] at h2
  obtain ⟨ev, hev⟩ : ∃ ev : (khovanovFunctor.obj (Cob3l.of (D.smoothing fun _ => O)) ⟶
      khovanovFunctor.obj (Cob3l.of (D.smoothing fun _ => O))) →+ ℤ,
      ∀ φ, ev φ = φ.hom (Pi.single S 1) S :=
    ⟨{ toFun := fun φ => φ.hom (Pi.single S 1) S
       map_zero' := rfl
       map_add' := fun _ _ => rfl }, fun _ => rfl⟩
  have h3 : n • ev (khovanovFunctor.map ((D.coblOp hD).map (X := fun _ => Cob3l.of O)
      (Y := fun _ => Cob3l.of O) (fun _ => b))) =
      ∑ a, ev (khovanovFunctor.map
        ((D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of (O' a))
            (fun _ => f a) ≫
          (D.coblOp hD).map (X := fun _ => Cob3l.of (O' a)) (Y := fun _ => Cob3l.of O)
            (fun _ => g a))) + ev (𝟙 _) :=
    (map_zsmul ev n _).symm.trans ((congrArg ev h2).trans ((map_add ev _ _).trans
      (congrArg (· + ev (𝟙 _)) (map_sum ev _ _))))
  have e1 : ∀ a, ev (khovanovFunctor.map
      ((D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of (O' a))
          (fun _ => f a) ≫
        (D.coblOp hD).map (X := fun _ => Cob3l.of (O' a)) (Y := fun _ => Cob3l.of O)
          (fun _ => g a))) = 0 := fun a =>
    (congrArg ev (khovanovFunctor.map_comp _ _)).trans ((hev _).trans (by
      change (khovanovFunctor.map ((D.coblOp hD).map (X := fun _ => Cob3l.of (O' a))
        (Y := fun _ => Cob3l.of O) (fun _ => g a))).hom
        ((khovanovFunctor.map ((D.coblOp hD).map (X := fun _ => Cob3l.of O)
          (Y := fun _ => Cob3l.of (O' a)) fun _ => f a)).hom (Pi.single S 1)) S = 0
      rw [hf a, map_zero]
      rfl))
  have e2 : ev (𝟙 _) = 1 := (hev _).trans (by
    change (Pi.single S (1 : ℤ) : Finset (D.smoothing fun _ => O).Loop → ℤ) S = 1
    exact Pi.single_eq_same S 1)
  rw [Finset.sum_eq_zero fun a _ => e1 a, zero_add, e2, smul_eq_mul] at h3
  exact Int.eq_one_or_neg_one_of_mul_eq_one h3

/-- **Only the multiples `1` and `-1` of an endomorphism of a smoothing can be the identity
plus morphisms through maps that miss a state after closing up.**  Let the disk be closed up
by a planar arc diagram `D`, and let `f a` be morphisms into the smoothing `O` whose closures
have no component on the basis vector of a state `S` of the closure of `O` under Khovanov's
topological field theory.  If `n • b = ∑ a, g a ≫ f a + 𝟙`, then `n` is `1` or `-1`. -/
theorem Cob3l.eq_one_or_neg_one_of_zsmul_eq_sum_comp_add_id {k : ℕ}
    (D : ArcDiagram (Fin 1) (fun _ => k) 0) (hD : D.IsDrawable) {O : Smoothing k} {α : Type}
    [Fintype α] (O' : α → Smoothing k) (f : ∀ a, Cob3l.of (O' a) ⟶ Cob3l.of O)
    (g : ∀ a, Cob3l.of O ⟶ Cob3l.of (O' a)) (S : Finset (D.smoothing fun _ => O).Loop)
    (hf : ∀ a (v : Finset (D.smoothing fun _ => O' a).Loop → ℤ),
      (khovanovFunctor.map ((D.coblOp hD).map (X := fun _ => Cob3l.of (O' a))
        (Y := fun _ => Cob3l.of O) fun _ => f a)).hom v S = 0)
    {n : ℤ} {b : Cob3l.of O ⟶ Cob3l.of O} (h : n • b = ∑ a, g a ≫ f a + 𝟙 (Cob3l.of O)) :
    n = 1 ∨ n = -1 := by
  -- close up the identity by the arc diagram
  have h1 : n • (D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of O)
      (fun _ => b) =
      ∑ a, (D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of (O' a))
          (fun _ => g a) ≫
        (D.coblOp hD).map (X := fun _ => Cob3l.of (O' a)) (Y := fun _ => Cob3l.of O)
          (fun _ => f a) + 𝟙 _ := by
    rw [← D.coblOp_map_const_zsmul hD, h, D.coblOp_map_const_add hD, D.coblOp_map_const_sum hD]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ((D.coblOp hD).map_id _)
    exact (D.coblOp hD).map_comp (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of (O' a))
      (Z := fun _ => Cob3l.of O) (fun _ => g a) (fun _ => f a)
  -- apply Khovanov's topological field theory and read the coefficient of the state `S`
  have h2 := congrArg khovanovFunctor.map h1
  rw [Functor.map_zsmul, Functor.map_add, Functor.map_sum, khovanovFunctor.map_id] at h2
  obtain ⟨ev, hev⟩ : ∃ ev : (khovanovFunctor.obj (Cob3l.of (D.smoothing fun _ => O)) ⟶
      khovanovFunctor.obj (Cob3l.of (D.smoothing fun _ => O))) →+ ℤ,
      ∀ φ, ev φ = φ.hom (Pi.single S 1) S :=
    ⟨{ toFun := fun φ => φ.hom (Pi.single S 1) S
       map_zero' := rfl
       map_add' := fun _ _ => rfl }, fun _ => rfl⟩
  have h3 : n • ev (khovanovFunctor.map ((D.coblOp hD).map (X := fun _ => Cob3l.of O)
      (Y := fun _ => Cob3l.of O) (fun _ => b))) =
      ∑ a, ev (khovanovFunctor.map
        ((D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of (O' a))
            (fun _ => g a) ≫
          (D.coblOp hD).map (X := fun _ => Cob3l.of (O' a)) (Y := fun _ => Cob3l.of O)
            (fun _ => f a))) + ev (𝟙 _) :=
    (map_zsmul ev n _).symm.trans ((congrArg ev h2).trans ((map_add ev _ _).trans
      (congrArg (· + ev (𝟙 _)) (map_sum ev _ _))))
  have e1 : ∀ a, ev (khovanovFunctor.map
      ((D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of (O' a))
          (fun _ => g a) ≫
        (D.coblOp hD).map (X := fun _ => Cob3l.of (O' a)) (Y := fun _ => Cob3l.of O)
          (fun _ => f a))) = 0 := fun a =>
    (congrArg ev (khovanovFunctor.map_comp _ _)).trans ((hev _).trans (hf a _))
  have e2 : ev (𝟙 _) = 1 := (hev _).trans (by
    change (Pi.single S (1 : ℤ) : Finset (D.smoothing fun _ => O).Loop → ℤ) S = 1
    exact Pi.single_eq_same S 1)
  rw [Finset.sum_eq_zero fun a _ => e1 a, zero_add, e2, smul_eq_mul] at h3
  exact Int.eq_one_or_neg_one_of_mul_eq_one h3

section Triangle

/-- **A cobordism of degree `-1` that does not raise the number of circles kills the lowest
state.**  If the closure of the cobordism `C` by the planar arc diagram `D` has no more circles
at its top than at its bottom and `C` has degree `-1`, then Khovanov's topological field
theory sends the state of the bottom in which every circle carries `v₋` to zero. -/
theorem ArcDiagram.khovanovFunctor_map_coblOp_homMk_single_univ {k : ℕ}
    (D : ArcDiagram (Fin 1) (fun _ => k) 0) (hD : D.IsDrawable) {O O' : Smoothing k}
    (C : Cobordism O O') (hC : C.degree = -1)
    (hc : Fintype.card (D.smoothing fun _ => O').Loop ≤
      Fintype.card (D.smoothing fun _ => O).Loop) :
    (khovanovFunctor.map ((D.coblOp hD).map (X := fun _ => Cob3l.of O)
      (Y := fun _ => Cob3l.of O') fun _ => Cob3l.homMk C)).hom (Pi.single Finset.univ 1) =
        0 := by
  rw [D.coblOp_map hD (fun _ => C)]
  refine funext fun (S' : Finset (D.smoothing fun _ => O').Loop) => ?_
  by_contra hne
  have h1 : (D.map fun _ => C).khovanovEntry Finset.univ S' ≠ 0 := fun h0 =>
    hne ((Cob3l.khovanovCoeff_homMk _ _ _).trans h0)
  have h2 := (D.map fun _ => C).stateDegree_eq_of_khovanovEntry_ne_zero h1
  have h3 := Finset.card_le_univ S'
  rw [D.degree_map hD, Fin.sum_univ_one, hC] at h2
  unfold Smoothing.stateDegree at h2
  rw [Finset.card_univ] at h2
  omega

/-- **A cobordism of degree `-1` that does not lower the number of circles misses the highest
state.**  If the closure of the cobordism `C` by the planar arc diagram `D` has no more circles
at its bottom than at its top and `C` has degree `-1`, then under Khovanov's topological field
theory no vector of the bottom has a component on the state of the top in which every circle
carries `v₊`. -/
theorem ArcDiagram.khovanovFunctor_map_coblOp_homMk_apply_empty {k : ℕ}
    (D : ArcDiagram (Fin 1) (fun _ => k) 0) (hD : D.IsDrawable) {O O' : Smoothing k}
    (C : Cobordism O' O) (hC : C.degree = -1)
    (hc : Fintype.card (D.smoothing fun _ => O').Loop ≤
      Fintype.card (D.smoothing fun _ => O).Loop)
    (v : Finset (D.smoothing fun _ => O').Loop → ℤ) :
    (khovanovFunctor.map ((D.coblOp hD).map (X := fun _ => Cob3l.of O')
      (Y := fun _ => Cob3l.of O) fun _ => Cob3l.homMk C)).hom v ∅ = 0 := by
  rw [D.coblOp_map hD (fun _ => C)]
  refine (khovanovFunctor_map_homMk (D.map fun _ => C) v ∅).trans
    (Finset.sum_eq_zero fun S _ => ?_)
  by_contra hne
  have h1 : (D.map fun _ => C).khovanovEntry S ∅ ≠ 0 := fun h0 =>
    hne (by rw [h0, mul_zero])
  have h2 := (D.map fun _ => C).stateDegree_eq_of_khovanovEntry_ne_zero h1
  rw [D.degree_map hD, Fin.sum_univ_one, hC] at h2
  unfold Smoothing.stateDegree at h2
  rw [Finset.card_empty] at h2
  omega

/-- The cobordism between the models of the two ends of an edge of the cube of the triangle
before the move, whichever strands are over, has degree `-1`. -/
theorem degree_cob_overState_of_isCubeEdge (o : Fin 3 → Bool) {s s' : Fin 3 → Bool}
    (h : IsCubeEdge s s') :
    (triModelL_isTriModel.cob
      ((triT o).overState s)
      ((triT o).overState s')).degree = -1 := by
  have h1 : ∀ c : Fin 3,
      (if (triT o).overState s c =
          (triT o).overState s' c
        then (0 : ℤ) else -1) = if s c = s' c then (0 : ℤ) else -1 := by
    intro c
    change (if (s c == o c) = (s' c == o c) then (0 : ℤ) else -1) = _
    cases s c <;> cases s' c <;> cases o c <;> rfl
  rw [triModelL_isTriModel.degree_cob triArcs_isDrawable, Finset.sum_congr rfl fun c _ => h1 c,
    sum_ite_eq_neg_one_of_isCubeEdge h]

/-- No edge of the cube with three coordinates ends at its lowest vertex. -/
theorem not_isCubeEdge_bottom_three : ∀ s : Fin 3 → Bool, ¬ IsCubeEdge s fun _ => false := by
  decide

/-- No edge of the cube with three coordinates starts at its highest vertex. -/
theorem not_isCubeEdge_top_three : ∀ s : Fin 3 → Bool, ¬ IsCubeEdge (fun _ => true) s := by
  decide

/-- **The unit argument at the lowest vertex of the cube of the triangle.**  Let the disk be
closed up by a planar arc diagram `D` so that the model of no neighbour of the lowest
smoothing of the triangle has more circles in its closure than the model of the lowest
smoothing.  If `n` times a chain endomorphism of the formal complex of the cube is homotopic
to the identity, then `n` is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_homotopy_of_bottom (o : Fin 3 → Bool)
    (D : ArcDiagram (Fin 1) (fun _ => 6) 0) (hD : D.IsDrawable)
    (hc : ∀ s : Fin 3 → Bool, IsCubeEdge (fun _ => false) s →
      Fintype.card (D.smoothing fun _ => triModelL
        ((triT o).overState s)).Loop ≤
      Fintype.card (D.smoothing fun _ => triModelL
        ((triT o).overState fun _ => false)).Loop)
    (hT : IsCommCube (triT o).cubeEdgeMap)
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ) (n : ℤ)
    (β : cubeComplex _ hT lo so shift ⟶ cubeComplex _ hT lo so shift)
    (H : Homotopy (n • β) (𝟙 _)) : n = 1 ∨ n = -1 := by
  obtain ⟨b, k, hb⟩ := exists_zsmul_eq_sum_add_id_of_homotopy hT lo so shift n β H
    (fun _ => false) not_isCubeEdge_bottom_three
  have hnat := triModelL_isTriModel.vertexIso_naturality triArcs_isRegions o
  generalize triModelL_isTriModel.vertexIso triArcs_isRegions o = θ at hnat
  obtain ⟨f, hf⟩ : ∃ f : ∀ s, Cob3l.of (triModelL ((triT o).overState fun _ => false)) ⟶
      Cob3l.of (triModelL ((triT o).overState s)), ∀ s, f s = (θ fun _ => false).inv ≫
      cubeEdge (triT o).cubeEdgeMap lo (fun _ => false) s ≫ (θ s).hom := ⟨_, fun _ => rfl⟩
  refine Cob3l.eq_one_or_neg_one_of_zsmul_eq_sum_add_id D hD
    (fun s => triModelL ((triT o).overState s)) f
    (fun s => (θ s).inv ≫ k s ≫ (θ fun _ => false).hom) Finset.univ ?_
    (b := (θ fun _ => false).inv ≫ b ≫ (θ fun _ => false).hom) ?_
  · intro s
    rw [hf s]
    by_cases hs : IsCubeEdge (fun _ => false) s
    · have h1 : (θ fun _ => false).inv ≫
          cubeEdge (triT o).cubeEdgeMap lo
            (fun _ => false) s ≫ (θ s).hom =
          cubeSign lo (fun _ => false) s • Cob3l.homMk (triModelL_isTriModel.cob
            ((triT o).overState fun _ => false)
            ((triT o).overState s)) := by
        rw [cubeEdge_eq _ lo hs, Preadditive.zsmul_comp, Preadditive.comp_zsmul, hnat,
          Iso.inv_hom_id_assoc]
      rw [h1, D.coblOp_map_const_zsmul hD, Functor.map_zsmul]
      exact (congrArg (fun w => cubeSign lo (fun _ => false) s • w)
        (D.khovanovFunctor_map_coblOp_homMk_single_univ hD _
          (degree_cob_overState_of_isCubeEdge o hs) (hc s hs))).trans (smul_zero _)
    · have h0 : (θ fun _ => false).inv ≫ cubeEdge (triT o).cubeEdgeMap lo (fun _ => false) s ≫
          (θ s).hom = 0 := by
        rw [cubeEdge_eq_zero _ lo hs, Limits.zero_comp, Limits.comp_zero]
      rw [h0, (D.isSlotAdditive_coblOp hD).map_eq_zero _ 0 rfl, Functor.map_zero]
      rfl
  · rw [← Preadditive.comp_zsmul, ← Preadditive.zsmul_comp, hb, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp,
      Iso.inv_hom_id]
    refine congrArg (· + 𝟙 _) (Finset.sum_congr rfl fun s _ => ?_)
    simp only [hf, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The unit argument at the highest vertex of the cube of the triangle.**  Let the disk be
closed up by a planar arc diagram `D` so that the model of no neighbour of the highest
smoothing of the triangle has more circles in its closure than the model of the highest
smoothing.  If `n` times a chain endomorphism of the formal complex of the cube is homotopic
to the identity, then `n` is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_homotopy_of_top (o : Fin 3 → Bool)
    (D : ArcDiagram (Fin 1) (fun _ => 6) 0) (hD : D.IsDrawable)
    (hc : ∀ s : Fin 3 → Bool, IsCubeEdge s (fun _ => true) →
      Fintype.card (D.smoothing fun _ => triModelL
        ((triT o).overState s)).Loop ≤
      Fintype.card (D.smoothing fun _ => triModelL
        ((triT o).overState fun _ => true)).Loop)
    (hT : IsCommCube (triT o).cubeEdgeMap)
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ) (n : ℤ)
    (β : cubeComplex _ hT lo so shift ⟶ cubeComplex _ hT lo so shift)
    (H : Homotopy (n • β) (𝟙 _)) : n = 1 ∨ n = -1 := by
  obtain ⟨b, k, hb⟩ := exists_zsmul_eq_sum_comp_cubeEdge_add_id_of_homotopy hT lo so shift n β H
    (fun _ => true) not_isCubeEdge_top_three
  have hnat := triModelL_isTriModel.vertexIso_naturality triArcs_isRegions o
  generalize triModelL_isTriModel.vertexIso triArcs_isRegions o = θ at hnat
  obtain ⟨f, hf⟩ : ∃ f : ∀ s, Cob3l.of (triModelL ((triT o).overState s)) ⟶
      Cob3l.of (triModelL ((triT o).overState fun _ => true)), ∀ s, f s = (θ s).inv ≫
      cubeEdge (triT o).cubeEdgeMap lo s (fun _ => true) ≫ (θ fun _ => true).hom :=
    ⟨_, fun _ => rfl⟩
  refine Cob3l.eq_one_or_neg_one_of_zsmul_eq_sum_comp_add_id D hD
    (fun s => triModelL ((triT o).overState s)) f
    (fun s => (θ fun _ => true).inv ≫ k s ≫ (θ s).hom) ∅ ?_
    (b := (θ fun _ => true).inv ≫ b ≫ (θ fun _ => true).hom) ?_
  · intro s v
    rw [hf s]
    by_cases hs : IsCubeEdge s (fun _ => true)
    · have h1 : (θ s).inv ≫
          cubeEdge (triT o).cubeEdgeMap lo s
            (fun _ => true) ≫ (θ fun _ => true).hom =
          cubeSign lo s (fun _ => true) • Cob3l.homMk (triModelL_isTriModel.cob
            ((triT o).overState s)
            ((triT o).overState fun _ => true)) := by
        rw [cubeEdge_eq _ lo hs, Preadditive.zsmul_comp, Preadditive.comp_zsmul, hnat,
          Iso.inv_hom_id_assoc]
      rw [h1, D.coblOp_map_const_zsmul hD, Functor.map_zsmul]
      exact (congrArg (fun w => cubeSign lo s (fun _ => true) • w)
        (D.khovanovFunctor_map_coblOp_homMk_apply_empty hD _
          (degree_cob_overState_of_isCubeEdge o hs) (hc s hs) v)).trans (smul_zero _)
    · have h0 : (θ s).inv ≫ cubeEdge (triT o).cubeEdgeMap lo s (fun _ => true) ≫
          (θ fun _ => true).hom = 0 := by
        rw [cubeEdge_eq_zero _ lo hs, Limits.zero_comp, Limits.comp_zero]
      rw [h0, (D.isSlotAdditive_coblOp hD).map_eq_zero _ 0 rfl, Functor.map_zero]
      rfl
  · rw [← Preadditive.comp_zsmul, ← Preadditive.zsmul_comp, hb, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp,
      Iso.inv_hom_id]
    refine congrArg (· + 𝟙 _) (Finset.sum_congr rfl fun s _ => ?_)
    simp only [hf, Category.assoc, Iso.hom_inv_id_assoc]

/-- The arc diagram that closes up a disk with six marked points by the three arcs given by a
table `p`: one hole carrying the six marked points, the arc from the marked point `i` ending
at `p i`, no closed arc, and no marked point on the outer circle. -/
def closeTable (p : Fin 6 → Fin 6) (h : (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i := by decide) :
    ArcDiagram (Fin 1) (fun _ => 6) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, p y.2⟩)
  pair_pair := by
    rintro (q | ⟨i, y⟩)
    · exact q.elim0
    · exact congrArg (fun z => (Sum.inr ⟨i, z⟩ : ArcEnd (Fin 1) (fun _ => 6) 0)) (h.1 y)
  pair_ne := by
    rintro (q | ⟨i, y⟩)
    · exact q.elim0
    · exact fun e => h.2 y (by simpa using e)
  loops := 0

/-- For the triangle whose odd strands are over at the crossings with bit `1` in `000`, the model
`111` of the lowest smoothing, closed up by its own arcs, has at least as many circles as the
closure of the model of each neighbouring smoothing by the same arcs. -/
theorem card_loop_closeTable_le_bottom_000 : ∀ s : Fin 3 → Bool, IsCubeEdge (fun _ => false) s →
    Fintype.card ((closeTable ![5, 4, 3, 2, 1, 0]).smoothing fun _ => triModelL
      ((triT ![false, false, false]).overState
        s)).Loop ≤
    Fintype.card ((closeTable ![5, 4, 3, 2, 1, 0]).smoothing fun _ => triModelL
      ((triT ![false, false, false]).overState
        fun _ => false)).Loop := by
  decide +kernel

/-- For the triangle whose odd strands are over at the crossings with bit `1` in `011`, the model
`100` of the lowest smoothing, closed up by its own arcs, has at least as many circles as the
closure of the model of each neighbouring smoothing by the same arcs. -/
theorem card_loop_closeTable_le_bottom_011 : ∀ s : Fin 3 → Bool, IsCubeEdge (fun _ => false) s →
    Fintype.card ((closeTable ![3, 2, 1, 0, 5, 4]).smoothing fun _ => triModelL
      ((triT ![false, true, true]).overState
        s)).Loop ≤
    Fintype.card ((closeTable ![3, 2, 1, 0, 5, 4]).smoothing fun _ => triModelL
      ((triT ![false, true, true]).overState
        fun _ => false)).Loop := by
  decide +kernel

/-- For the triangle whose odd strands are over at the crossings with bit `1` in `110`, the model
`001` of the lowest smoothing, closed up by its own arcs, has at least as many circles as the
closure of the model of each neighbouring smoothing by the same arcs. -/
theorem card_loop_closeTable_le_bottom_110 : ∀ s : Fin 3 → Bool, IsCubeEdge (fun _ => false) s →
    Fintype.card ((closeTable ![1, 0, 5, 4, 3, 2]).smoothing fun _ => triModelL
      ((triT ![true, true, false]).overState
        s)).Loop ≤
    Fintype.card ((closeTable ![1, 0, 5, 4, 3, 2]).smoothing fun _ => triModelL
      ((triT ![true, true, false]).overState
        fun _ => false)).Loop := by
  decide +kernel

/-- For the triangle whose odd strands are over at the crossings with bit `1` in `111`, the model
`111` of the highest smoothing, closed up by its own arcs, has at least as many circles as the
closure of the model of each neighbouring smoothing by the same arcs. -/
theorem card_loop_closeTable_le_top_111 : ∀ s : Fin 3 → Bool, IsCubeEdge s (fun _ => true) →
    Fintype.card ((closeTable ![5, 4, 3, 2, 1, 0]).smoothing fun _ => triModelL
      ((triT ![true, true, true]).overState
        s)).Loop ≤
    Fintype.card ((closeTable ![5, 4, 3, 2, 1, 0]).smoothing fun _ => triModelL
      ((triT ![true, true, true]).overState
        fun _ => true)).Loop := by
  decide +kernel

/-- For the triangle whose odd strands are over at the crossings with bit `1` in `100`, the model
`100` of the highest smoothing, closed up by its own arcs, has at least as many circles as the
closure of the model of each neighbouring smoothing by the same arcs. -/
theorem card_loop_closeTable_le_top_100 : ∀ s : Fin 3 → Bool, IsCubeEdge s (fun _ => true) →
    Fintype.card ((closeTable ![3, 2, 1, 0, 5, 4]).smoothing fun _ => triModelL
      ((triT ![true, false, false]).overState
        s)).Loop ≤
    Fintype.card ((closeTable ![3, 2, 1, 0, 5, 4]).smoothing fun _ => triModelL
      ((triT ![true, false, false]).overState
        fun _ => true)).Loop := by
  decide +kernel

/-- For the triangle whose odd strands are over at the crossings with bit `1` in `001`, the model
`001` of the highest smoothing, closed up by its own arcs, has at least as many circles as the
closure of the model of each neighbouring smoothing by the same arcs. -/
theorem card_loop_closeTable_le_top_001 : ∀ s : Fin 3 → Bool, IsCubeEdge s (fun _ => true) →
    Fintype.card ((closeTable ![1, 0, 5, 4, 3, 2]).smoothing fun _ => triModelL
      ((triT ![false, false, true]).overState
        s)).Loop ≤
    Fintype.card ((closeTable ![1, 0, 5, 4, 3, 2]).smoothing fun _ => triModelL
      ((triT ![false, false, true]).overState
        fun _ => true)).Loop := by
  decide +kernel

end Triangle

/-- **Only the multiples `1` and `-1` of a chain endomorphism of the cube of the triangle are
homotopic to the identity.**  For the triangle before the third Reidemeister move, with any
heights of its three strands: if `n` times a chain endomorphism of the formal complex of its
cube is homotopic to the identity, then `n` is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_homotopy_triangle (o₀ o₁ o₂ : Bool)
    (ho : ¬ (o₀ = true ∧ o₁ = false ∧ o₂ = true) ∧ ¬ (o₀ = false ∧ o₁ = true ∧ o₂ = false))
    (hT : IsCommCube
      (triT ![o₀, o₁, o₂]).cubeEdgeMap)
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ) (n : ℤ)
    (β : cubeComplex _ hT lo so shift ⟶ cubeComplex _ hT lo so shift)
    (H : Homotopy (n • β) (𝟙 _)) : n = 1 ∨ n = -1 := by
  cases o₀ <;> cases o₁ <;> cases o₂
  · exact eq_one_or_neg_one_of_homotopy_of_bottom _ (closeTable ![5, 4, 3, 2, 1, 0]) (by decide)
      card_loop_closeTable_le_bottom_000 hT lo so shift n β H
  · exact eq_one_or_neg_one_of_homotopy_of_top _ (closeTable ![1, 0, 5, 4, 3, 2]) (by decide)
      card_loop_closeTable_le_top_001 hT lo so shift n β H
  · exact absurd ⟨rfl, rfl, rfl⟩ ho.2
  · exact eq_one_or_neg_one_of_homotopy_of_bottom _ (closeTable ![3, 2, 1, 0, 5, 4]) (by decide)
      card_loop_closeTable_le_bottom_011 hT lo so shift n β H
  · exact eq_one_or_neg_one_of_homotopy_of_top _ (closeTable ![3, 2, 1, 0, 5, 4]) (by decide)
      card_loop_closeTable_le_top_100 hT lo so shift n β H
  · exact absurd ⟨rfl, rfl, rfl⟩ ho.1
  · exact eq_one_or_neg_one_of_homotopy_of_bottom _ (closeTable ![1, 0, 5, 4, 3, 2]) (by decide)
      card_loop_closeTable_le_bottom_110 hT lo so shift n β H
  · exact eq_one_or_neg_one_of_homotopy_of_top _ (closeTable ![5, 4, 3, 2, 1, 0]) (by decide)
      card_loop_closeTable_le_top_111 hT lo so shift n β H

end BarNatan
