import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.AffineFunctions
import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.Constant

/-!
# Closed one-forms on a simplicial set

A one-cocycle on a simplicial set `S` is given by functions on the vertices of its simplices, up to
constants. It has a closed one-form, and over a `ℚ`-algebra every closed one-form on `S` is the sum
of the form of a cocycle and the differential of a function (de Rham's theorem in degree one).
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.PolynomialForm Opposite Simplicial

noncomputable section

namespace ComplementaryLemmas.PolynomialForms

/-- The simplicial set of the functions on the vertices that vanish at the first vertex: a map of
simplices restricts a function and subtracts its value at the first vertex. A map from `S` to it is
a one-cocycle on `S`. -/
def vertexFunctions (K : Type u) [AddCommGroup K] : SSet.{u} where
  obj a := {c : Fin (a.unop.len + 1) → K // c 0 = 0}
  map θ := ↾fun c => ⟨fun j => c.1 (θ.unop.toOrderHom j) - c.1 (θ.unop.toOrderHom 0), sub_self _⟩
  map_id a := by
    ext c j
    exact (congrArg (c.1 j - ·) c.2).trans (sub_zero _)
  map_comp θ φ := by
    ext c j
    exact (sub_sub_sub_cancel_right _ _ _).symm

variable {K : Type u} [CommRing K] {S : SSet.{u}}

/-- The values of a cocycle at a vertex of the simplices, as a function on the simplices. -/
def heights (u : S ⟶ vertexFunctions K) (a : SimplexCategory) (j : Fin (a.len + 1)) :
    ((functions K).obj (op S)).obj a :=
  fun s : S.obj (op a) => (u.app (op a) s).1 j

/-- The values of a cocycle on a face of a simplex. -/
theorem cocycle_map (u : S ⟶ vertexFunctions K) {a b : SimplexCategory} (θ : a ⟶ b)
    (s : S.obj (op b)) (j : Fin (a.len + 1)) : (u.app (op a) (S.map θ.op s)).1 j =
      (u.app (op b) s).1 (θ.toOrderHom j) - (u.app (op b) s).1 (θ.toOrderHom 0) :=
  congrArg (fun c : (vertexFunctions K).obj (op a) => c.1 j)
    (ConcreteCategory.congr_hom (u.naturality θ.op) s)

/-- The values of a cocycle on a face of a simplex, as functions. -/
theorem heights_map (u : S ⟶ vertexFunctions K) {a b : SimplexCategory} (θ : a ⟶ b)
    (j : Fin (a.len + 1)) :
    (((functions K).obj (op S)).map θ).hom (heights u a j) =
      heights u b (θ.toOrderHom j) - heights u b (θ.toOrderHom 0) :=
  funext fun s => cocycle_map u θ s j

/-- The differentials of the affine functions with the values of a cocycle. -/
def oneFormFamily (u : S ⟶ vertexFunctions K) : AllForms ((functions K).obj (op S)) :=
  fun a => d (affineFunction (heights u a))

/-- The forms of a cocycle are compatible. -/
theorem oneFormFamily_mem_familyPiece (u : S ⟶ vertexFunctions K) :
    oneFormFamily u ∈ familyPiece ((functions K).obj (op S)) 1 1 := by
  refine ⟨fun a => ⟨d_form (affineFunction_mem_form _), d_mem_totalDegreeLE ?_⟩, fun a b θ => ?_⟩
  · rw [totalDegreeLE, pow_one]
    exact affineFunction_mem_affineForms _
  · change pullback _ (d (affineFunction _)) = mapCoeff _ (d (affineFunction _))
    rw [pullback_d, pullback_affineFunction, mapCoeff_d, mapCoeff_affineFunction,
      ← d_affineFunction_sub_const _ (heights u b (θ.toOrderHom 0))]
    exact congrArg (fun c => d (affineFunction c)) (funext fun j => (heights_map u θ j).symm)

/-- The closed one-form of a cocycle. -/
def oneForm (u : S ⟶ vertexFunctions K) : families ((functions K).obj (op S)) :=
  ⟨oneFormFamily u, Submodule.mem_iSup_of_mem (1, 1) (oneFormFamily_mem_familyPiece u)⟩

/-- The form of a cocycle has exterior degree one. -/
theorem oneForm_mem_familyDeg (u : S ⟶ vertexFunctions K) :
    oneForm u ∈ familyDeg ((functions K).obj (op S)) (-1) :=
  mem_familyDeg_of_mem_familyPiece _ (oneFormFamily_mem_familyPiece u)

/-- The form of a cocycle is closed. -/
theorem allD_oneForm (u : S ⟶ vertexFunctions K) :
    allD ((functions K).obj (op S)) (oneForm u).1 = 0 :=
  funext fun _ => d_d _

/-- The product of the forms of two cocycles with proportional values is zero. -/
theorem oneForm_mul_eq_zero (u v : S ⟶ vertexFunctions K)
    (h : ∀ (a : SimplexCategory) (s : S.obj (op a)) (i j : Fin (a.len + 1)),
      (u.app (op a) s).1 i * (v.app (op a) s).1 j = (u.app (op a) s).1 j * (v.app (op a) s).1 i) :
    oneForm u * oneForm v = 0 :=
  Subtype.ext (funext fun a => d_affineFunction_mul_eq_zero _ _ fun i j =>
    funext fun s => h a s i j)

/-! ### Closed one-forms -/

/-- The bounds on the total degree are monotone. -/
theorem totalDegreeLE_mono {R : Type u} [CommRing R] {m p q : ℕ} (h : p ≤ q) :
    totalDegreeLE R m p ≤ totalDegreeLE R m q :=
  pow_le_pow_right' one_le_affineForms h

/-- The total degree of a compatible family is bounded. -/
theorem exists_mem_totalDegreeLE {B : SimplexCategory ⥤ CommAlgCat.{u} K} (x : families B) :
    ∃ p, ∀ a, x.1 a ∈ totalDegreeLE (B.obj a) a.len p := by
  refine families_induction B
    (C := fun x => ∃ p, ∀ a, x a ∈ totalDegreeLE (B.obj a) a.len p) ⟨0, fun a => zero_mem _⟩
    (fun i p x hx => ⟨p, fun a => (hx.1 a).2⟩) (fun x y hx hy => ?_) x.2
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨max p q, fun a => add_mem (totalDegreeLE_mono (le_max_left p q) (hp a))
    (totalDegreeLE_mono (le_max_right p q) (hq a))⟩

/-- A closed one-form has primitives on the simplices, which are compatible up to constants. -/
theorem exists_primitives {B : SimplexCategory ⥤ CommAlgCat.{u} K} [∀ a, Algebra ℚ (B.obj a)]
    (x : families B) (hx : x ∈ familyDeg B (-1)) (hd : allD B x.1 = 0) :
    ∃ (p : ℕ) (f : AllForms B), (∀ a, f a ∈ form (B.obj a) a.len 0) ∧
      (∀ a, f a ∈ totalDegreeLE (B.obj a) a.len p) ∧ allD B f = x.1 ∧
      ∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b), ∃ κ : B.obj b,
        pullback θ.toOrderHom (f b) =
          mapCoeff (B.map θ).hom.toRingHom (f a) + algebraMap _ _ κ := by
  obtain ⟨p, hp⟩ := exists_mem_totalDegreeLE x
  choose f hf hfp hfx using fun a => exists_d_eq (x := x.1 a) (hx a) (hp a) (congrFun hd a)
  refine ⟨p, f, hf, hfp, funext hfx, fun a b θ => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_eq_algebraMap_of_d_eq_zero
    (x := pullback θ.toOrderHom (f b) - mapCoeff (B.map θ).hom.toRingHom (f a))
    (sub_mem (pullback_form _ (hf b)) (mapCoeff_form _ (hf a))) (by
      rw [map_sub, ← pullback_d, ← mapCoeff_d, hfx, hfx, families_compatible x θ, sub_self])
  exact ⟨κ, by rw [← hκ, add_sub_cancel]⟩

/-- Functions on the simplices that are compatible up to constants become compatible when the affine
functions with the same values at the vertices are subtracted. -/
theorem sub_affineFunction_mem_familyPiece {B : SimplexCategory ⥤ CommAlgCat.{u} K} {p : ℕ}
    {f : AllForms B} (hf : ∀ a, f a ∈ form (B.obj a) a.len 0)
    (hp : ∀ a, f a ∈ totalDegreeLE (B.obj a) a.len p)
    (h : ∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b), ∃ κ : B.obj b,
      pullback θ.toOrderHom (f b) =
        mapCoeff (B.map θ).hom.toRingHom (f a) + algebraMap _ _ κ) :
    (fun a => f a - affineFunction fun j => vertexValue j (f a)) ∈ familyPiece B 0 (p + 1) := by
  refine ⟨fun a => ⟨sub_mem (hf a) (affineFunction_mem_form _), sub_mem
    (totalDegreeLE_mono p.le_succ (hp a)) (totalDegreeLE_mono (p := 1) (by omega) ?_)⟩,
    fun a b θ => ?_⟩
  · rw [totalDegreeLE, pow_one]
    exact affineFunction_mem_affineForms _
  · obtain ⟨κ, hκ⟩ := h θ
    have e : affineFunction ((fun j => vertexValue j (f b)) ∘ θ.toOrderHom) =
        affineFunction ((B.map θ).hom.toRingHom ∘ fun j => vertexValue j (f a)) +
          algebraMap _ _ κ := by
      rw [← sub_eq_iff_eq_add', ← affineFunction_sub, ← affineFunction_const]
      refine congrArg affineFunction (funext fun j => ?_)
      rw [Pi.sub_apply, Function.comp_apply, ← vertexValue_pullback, hκ, map_add,
        vertexValue_mapCoeff, AlgHom.commutes]
      exact add_sub_cancel_left _ _
    rw [map_sub, map_sub, pullback_affineFunction, mapCoeff_affineFunction, hκ, e,
      add_sub_add_right_eq_sub]

/-- De Rham's theorem in degree one: over a `ℚ`-algebra every closed one-form on a simplicial set is
the sum of the form of a cocycle and the differential of a function. -/
theorem exists_eq_oneForm_add [Algebra ℚ K] (x : families ((functions K).obj (op S)))
    (hx : x ∈ familyDeg ((functions K).obj (op S)) (-1))
    (hd : allD ((functions K).obj (op S)) x.1 = 0) :
    ∃ (u : S ⟶ vertexFunctions K) (g : families ((functions K).obj (op S))),
      g ∈ familyDeg ((functions K).obj (op S)) 0 ∧
        x.1 = (oneForm u).1 + allD ((functions K).obj (op S)) g.1 := by
  let (a : SimplexCategory) : Algebra ℚ (((functions K).obj (op S)).obj a) :=
    inferInstanceAs (Algebra ℚ (S.obj (op a) → K))
  obtain ⟨p, f, hf, hfp, hfx, hκ⟩ := exists_primitives x hx hd
  have hc ⦃a b : SimplexCategory⦄ (θ : a ⟶ b) (i j : Fin (a.len + 1)) :
      (((functions K).obj (op S)).map θ).hom (vertexValue j (f a) - vertexValue i (f a)) =
        vertexValue (θ.toOrderHom j) (f b) - vertexValue (θ.toOrderHom i) (f b) := by
    obtain ⟨κ, hκ⟩ := hκ θ
    rw [← vertexValue_pullback, ← vertexValue_pullback, hκ, map_add, map_add, vertexValue_mapCoeff,
      vertexValue_mapCoeff, AlgHom.commutes, AlgHom.commutes, add_sub_add_right_eq_sub, map_sub]
    rfl
  let u : S ⟶ vertexFunctions K :=
    { app := fun a => ↾fun s => ⟨fun j => (vertexValue j (f a.unop) - vertexValue 0 (f a.unop) :
        ((functions K).obj (op S)).obj a.unop) s, congrFun (sub_self _) s⟩
      naturality := fun b a θ => by
        ext s
        exact Subtype.ext (funext fun j => (congrFun (hc θ.unop 0 j) s).trans
          (sub_sub_sub_cancel_right _ _ _).symm) }
  have hu (a : SimplexCategory) :
      oneFormFamily u a = d (affineFunction fun j => vertexValue j (f a)) :=
    d_affineFunction_sub_const _ _
  have hg := sub_affineFunction_mem_familyPiece hf hfp hκ
  let g : families ((functions K).obj (op S)) := ⟨_, Submodule.mem_iSup_of_mem (0, p + 1) hg⟩
  have hg' : g ∈ familyDeg ((functions K).obj (op S)) (-((0 : ℕ) : ℤ)) :=
    mem_familyDeg_of_mem_familyPiece _ hg
  refine ⟨u, g, by rwa [Nat.cast_zero, neg_zero] at hg', funext fun a => ?_⟩
  change _ = oneFormFamily u a + d (f a - _)
  rw [hu, map_sub, add_sub_cancel, ← hfx]
  rfl

end ComplementaryLemmas.PolynomialForms
