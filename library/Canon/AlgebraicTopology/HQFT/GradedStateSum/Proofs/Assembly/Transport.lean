/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.CollaredMatrix
import Canon.Lemmas.HQFT.StateSum.Cylinder.Stack
import Canon.Lemmas.HQFT.StateSum.Marks

/-!
# Transport of collared matrices along X-homeomorphisms

An X-homeomorphism acts between two marks by the matrix of the cylinder from the image of the
first mark to the second.  From the laws of transport, gluing and homotopy of fillings collected
in `HQFT.StateSum.TransportLaws` these matrices compose and depend only on the isotopy class,
and the matrices of X-cobordisms are natural, multiply under gluing and do not change under
homotopies relative to the boundary.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

/-- The matrix of an X-homeomorphism between two marks. -/
def actMatrix {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M) (m' : Mark x N) :
    Matrix (m'.Col φ R) (m.Col φ R) k :=
  (cylMatrix φ R (m.push f) m').submatrix id ((Mark.pushIso f m).colEquiv φ R)

open Classical in
/-- The laws of fillings by which collared matrices are transported: fillings and collars follow
X-homeomorphisms and homotopies relative to the boundary, two fillings glue through a double
collar, a cylinder is filled by a collar, and isotopic X-homeomorphisms are connected by one. -/
structure TransportLaws : Prop extends CollarLaws.{u} φ R where
  map : ∀ {W W' : XCobordism.{u} X x 2} (F : W.XHomeomorph W') {a : Mark x W.xBase₀}
    {b : Mark x W.xBase₁} {a' : Mark x W'.xBase₀} {b' : Mark x W'.xBase₁}
    (i : Mark.Iso F.base₀ a a') (j : Mark.Iso F.base₁ b b') (Z : Filling W a b),
    ∃ Z' : Filling W' a' b',
      (Z'.value φ R).submatrix (j.colEquiv φ R) (i.colEquiv φ R) = Z.value φ R
  collar_natural : ∀ {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) {m : Mark x M}
    {m' : Mark x N} (i : Mark.Iso f m m'),
    (m'.collarValue φ R).submatrix (i.colEquiv φ R) (i.colEquiv φ R) = m.collarValue φ R
  homotopy : ∀ {W : XCobordism.{u} X x 2} {g : C(W.W, X)}
    {h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x}
    {h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x},
    W.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.W) →
    ∀ (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
      (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁),
    (∀ m, e₀.toDiffeomorph m = m) → (∀ m, e₁.toDiffeomorph m = m) →
    ∀ {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
      {a' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀}
      {b' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁}
      (i : Mark.Iso e₀ a a') (j : Mark.Iso e₁ b b') (Z : Filling W a b),
      ∃ Z' : Filling (XCobordism.mk W.toCobordism g h₀ h₁) a' b',
        (Z'.value φ R).submatrix (j.colEquiv φ R) (i.colEquiv φ R) = Z.value φ R
  glue : ∀ {W₀ W₁ W : XCobordism.{u} X x 2} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}
    (D : XCobordism.Gluing W₀ W₁ W f) {a : Mark x W₀.xBase₀} {b : Mark x W₀.xBase₁}
    {d : Mark x W₁.xBase₁} (Z₀ : Filling W₀ a b) (Z₁ : Filling W₁ (b.push f) d),
    ∃ Z : Filling W (a.push D.base₀) (d.push D.base₁),
      (Z.value φ R).submatrix ((Mark.pushIso D.base₁ d).colEquiv φ R)
          ((Mark.pushIso D.base₀ a).colEquiv φ R) =
        (Z₁.value φ R).submatrix id ((Mark.pushIso f b).colEquiv φ R) *
          b.collarValue φ R ^ 2 * Z₀.value φ R
  cylinder : ∀ {M : XManifold.{u} X x 2} {W : XCobordism.{u} X x 2} (D : M.Cylinder W)
    (m : Mark x M), ∃ Z : Filling W (m.push D.base₀) (m.push D.base₁),
      (Z.value φ R).submatrix ((Mark.pushIso D.base₁ m).colEquiv φ R)
          ((Mark.pushIso D.base₀ m).colEquiv φ R) = m.collarValue φ R
  isotopic : ∀ {M N : XManifold.{u} X x 2} (f g : M.XHomeomorph N), f.Isotopic g →
    ∀ m : Mark x M, ∃ Z : Filling N.cylinderCobordism (m.push f) (m.push g),
      (cylValue φ R Z).submatrix ((Mark.pushIso g m).colEquiv φ R)
          ((Mark.pushIso f m).colEquiv φ R) = m.collarValue φ R

variable {φ R} (L : TransportLaws.{u} φ R) {M N P Q : XManifold.{u} X x 2}
include L

namespace TransportLaws

/-- The projections follow isomorphisms of marks. -/
theorem idem_natural {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
    (i : Mark.Iso f m m') :
    (m'.idem φ R).submatrix (i.colEquiv φ R) (i.colEquiv φ R) = m.idem φ R := by
  classical
  simp only [Mark.idem, ← L.collar_natural f i]
  exact map_pow (Matrix.reindexAlgEquiv k k (i.colEquiv φ R).symm) (m'.collarValue φ R) 5

/-- Sandwiches follow isomorphisms of marks. -/
theorem sandwich_submatrix {f : M.XHomeomorph N} {g : P.XHomeomorph Q} {a : Mark x M}
    {a' : Mark x N} {b : Mark x P} {b' : Mark x Q} (i : Mark.Iso f a a') (j : Mark.Iso g b b')
    (Z : Matrix (b'.Col φ R) (a'.Col φ R) k) :
    (b'.idem φ R * Z * a'.idem φ R).submatrix (j.colEquiv φ R) (i.colEquiv φ R) =
      b.idem φ R * Z.submatrix (j.colEquiv φ R) (i.colEquiv φ R) * a.idem φ R := by
  classical
  rw [← L.idem_natural i, ← L.idem_natural j, submatrix_mul_equiv, submatrix_mul_equiv]

/-- The matrices of cylinders follow isomorphisms of marks. -/
theorem cylMatrix_natural {f : M.XHomeomorph N} {a b : Mark x M} {a' b' : Mark x N}
    (i : Mark.Iso f a a') (j : Mark.Iso f b b') :
    (cylMatrix φ R a' b').submatrix (j.colEquiv φ R) (i.colEquiv φ R) = cylMatrix φ R a b := by
  classical
  obtain ⟨Z⟩ := L.nonempty M.cylinderCobordism a b
  obtain ⟨Z', hZ'⟩ := L.map (XManifold.cylinderMap f) (i.ofEq fun _ => rfl)
    (j.ofEq fun _ => rfl) Z
  rw [L.cylMatrix_eq Z, L.cylMatrix_eq Z', L.sandwich_submatrix i j]
  refine congrArg (fun Y => b.idem φ R * Y * a.idem φ R) ?_
  rw [Mark.Iso.colEquiv_congr i (i.ofEq fun _ => rfl) rfl,
    Mark.Iso.colEquiv_congr j (j.ofEq fun _ => rfl) rfl]
  exact hZ'

/-- An X-homeomorphism may be computed through any image of the first mark. -/
theorem actMatrix_eq {f : M.XHomeomorph N} {m : Mark x M} {m₁ : Mark x N} (i : Mark.Iso f m m₁)
    (m' : Mark x N) :
    actMatrix φ R f m m' = (cylMatrix φ R m₁ m').submatrix id (i.colEquiv φ R) := by
  classical
  have h := L.cylMatrix_natural (Mark.pushIso f m) i
  rw [L.cylMatrix_self] at h
  rw [actMatrix, ← L.cylMatrix_mul (m.push f) m₁ m',
    ← submatrix_mul_equiv _ _ id (i.colEquiv φ R) ((Mark.pushIso f m).colEquiv φ R), h,
    ← L.idem_natural i, submatrix_mul_equiv, ← L.cylMatrix_self m₁, L.cylMatrix_mul]

/-- The matrix of a composite is the product of the matrices. -/
theorem actMatrix_comp (f : M.XHomeomorph N) (g : N.XHomeomorph P) (h : M.XHomeomorph P)
    (hh : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a)) (m : Mark x M)
    (m' : Mark x N) (m'' : Mark x P) :
    actMatrix φ R h m m'' = actMatrix φ R g m' m'' * actMatrix φ R f m m' := by
  classical
  let i : Mark.Iso h m ((m.push f).push g) :=
    ((Mark.pushIso f m).trans (Mark.pushIso g (m.push f))).ofEq fun a => hh a
  rw [L.actMatrix_eq i, actMatrix, actMatrix,
    ← L.cylMatrix_natural (Mark.pushIso g (m.push f)) (Mark.pushIso g m'),
    submatrix_submatrix, Function.comp_id, ← Equiv.coe_trans, submatrix_mul_equiv,
    L.cylMatrix_mul]
  refine congrArg (fun e : m.Col φ R ≃ _ => (cylMatrix φ R _ m'').submatrix id e) ?_
  exact (Mark.Iso.colEquiv_congr i ((Mark.pushIso f m).trans (Mark.pushIso g (m.push f))) rfl).trans
    (Mark.Iso.colEquiv_trans _ _)

/-- Isotopic X-homeomorphisms have the same matrices. -/
theorem actMatrix_isotopic (f g : M.XHomeomorph N) (hfg : f.Isotopic g) :
    actMatrix φ R f = actMatrix φ R g := by
  classical
  funext m m'
  obtain ⟨Z, hZ⟩ := L.isotopic f g hfg m
  have he : m.idem φ R * m.collarValue φ R * m.idem φ R = m.idem φ R := by
    rw [Mark.idem, ← pow_succ, ← pow_add, add_assoc, pow_five_add (L.collar_pow m)]
  have hcyl : (cylMatrix φ R (m.push f) (m.push g)).submatrix
      ((Mark.pushIso g m).colEquiv φ R) ((Mark.pushIso f m).colEquiv φ R) = m.idem φ R := by
    rw [L.cylMatrix_eq (a := m.push f) (b := m.push g) Z, L.sandwich_submatrix]
    exact (congrArg (fun Y => m.idem φ R * Y * m.idem φ R) hZ).trans he
  rw [actMatrix, ← L.cylMatrix_mul (m.push f) (m.push g) m',
    ← submatrix_mul_equiv _ _ id ((Mark.pushIso g m).colEquiv φ R)
      ((Mark.pushIso f m).colEquiv φ R), hcyl, ← L.idem_natural (Mark.pushIso g m),
    submatrix_mul_equiv, ← L.cylMatrix_self, L.cylMatrix_mul, actMatrix]

variable {W W' : XCobordism.{u} X x 2}

/-- A matrix that is the one of images of two marks intertwines the actions. -/
theorem intertwine {M₀ M₁ : XManifold.{u} X x 2} (e₀ : M₀.XHomeomorph W'.xBase₀)
    (e₁ : M₁.XHomeomorph W'.xBase₁) {a : Mark x M₀} {b : Mark x M₁}
    {Y : Matrix (b.Col φ R) (a.Col φ R) k}
    (h : (cobMatrix φ R W' (a.push e₀) (b.push e₁)).submatrix
      ((Mark.pushIso e₁ b).colEquiv φ R) ((Mark.pushIso e₀ a).colEquiv φ R) = Y)
    (a' : Mark x W'.xBase₀) (b' : Mark x W'.xBase₁) :
    cobMatrix φ R W' a' b' * actMatrix φ R e₀ a a' = actMatrix φ R e₁ b b' * Y := by
  classical
  rw [← h, actMatrix, actMatrix, submatrix_mul_equiv, L.cylMatrix_mul_cobMatrix,
    ← L.cobMatrix_mul_cylMatrix (W := W') (a.push e₀) a' b']
  rfl

/-- The matrices of X-cobordisms are natural. -/
theorem cobMatrix_natural (F : W.XHomeomorph W') (a : Mark x W.xBase₀) (b : Mark x W.xBase₁)
    (a' : Mark x W'.xBase₀) (b' : Mark x W'.xBase₁) :
    cobMatrix φ R W' a' b' * actMatrix φ R F.base₀ a a' =
      actMatrix φ R F.base₁ b b' * cobMatrix φ R W a b := by
  classical
  refine L.intertwine F.base₀ F.base₁ ?_ a' b'
  obtain ⟨Z⟩ := L.nonempty W a b
  obtain ⟨Z', hZ'⟩ := L.map F (Mark.pushIso F.base₀ a) (Mark.pushIso F.base₁ b) Z
  rw [L.cobMatrix_eq Z, L.cobMatrix_eq Z', L.sandwich_submatrix, hZ']

/-- Homotopies relative to the boundary do not change the matrices. -/
theorem cobMatrix_homotopy (W : XCobordism.{u} X x 2) (g : C(W.W, X))
    (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x)
    (hg : W.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.W))
    (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
    (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁)
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (a : Mark x W.xBase₀) (b : Mark x W.xBase₁)
    (a' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
    (b' : Mark x (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁) :
    cobMatrix φ R (XCobordism.mk W.toCobordism g h₀ h₁) a' b' * actMatrix φ R e₀ a a' =
      actMatrix φ R e₁ b b' * cobMatrix φ R W a b := by
  classical
  refine L.intertwine e₀ e₁ ?_ a' b'
  obtain ⟨Z⟩ := L.nonempty W a b
  obtain ⟨Z', hZ'⟩ := L.homotopy hg e₀ e₁ he₀ he₁ (Mark.pushIso e₀ a) (Mark.pushIso e₁ b) Z
  rw [L.cobMatrix_eq Z, L.cobMatrix_eq Z', L.sandwich_submatrix, hZ']

/-- The matrix of a cylinder carries the one end to the other. -/
theorem cobMatrix_cylinder (D : M.Cylinder W) (m : Mark x M) (a : Mark x W.xBase₀)
    (b : Mark x W.xBase₁) :
    cobMatrix φ R W a b * actMatrix φ R D.base₀ m a = actMatrix φ R D.base₁ m b := by
  classical
  have h : (cobMatrix φ R W (m.push D.base₀) (m.push D.base₁)).submatrix
      ((Mark.pushIso D.base₁ m).colEquiv φ R) ((Mark.pushIso D.base₀ m).colEquiv φ R) =
      m.idem φ R := by
    obtain ⟨Z, hZ⟩ := L.cylinder D m
    rw [L.cobMatrix_eq Z, L.sandwich_submatrix, hZ, Mark.idem, ← pow_succ, ← pow_add,
      add_assoc, pow_five_add (L.collar_pow m)]
  rw [L.intertwine D.base₀ D.base₁ h a b, actMatrix,
    ← L.idem_natural (Mark.pushIso D.base₁ m), submatrix_mul_equiv, ← L.cylMatrix_self,
    L.cylMatrix_mul]

/-- Under gluing the matrices multiply. -/
theorem cobMatrix_gluing {W₀ W₁ W : XCobordism.{u} X x 2}
    (f : W₀.xBase₁.XHomeomorph W₁.xBase₀) (D : XCobordism.Gluing W₀ W₁ W f)
    (a : Mark x W₀.xBase₀) (b : Mark x W₀.xBase₁) (c : Mark x W₁.xBase₀)
    (d : Mark x W₁.xBase₁) (a' : Mark x W.xBase₀) (d' : Mark x W.xBase₁) :
    cobMatrix φ R W a' d' * actMatrix φ R D.base₀ a a' =
      actMatrix φ R D.base₁ d d' *
        (cobMatrix φ R W₁ c d * (actMatrix φ R f b c * cobMatrix φ R W₀ a b)) := by
  classical
  refine L.intertwine D.base₀ D.base₁ ?_ a' d'
  have hact : cobMatrix φ R W₁ c d * actMatrix φ R f b c =
      (cobMatrix φ R W₁ (b.push f) d).submatrix id ((Mark.pushIso f b).colEquiv φ R) := by
    rw [← L.cobMatrix_mul_cylMatrix (b.push f) c d,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    rfl
  obtain ⟨Z₀⟩ := L.nonempty W₀ a b
  obtain ⟨Z₁⟩ := L.nonempty W₁ (b.push f) d
  have hd : (cobMatrix φ R W₁ (b.push f) d).submatrix id ((Mark.pushIso f b).colEquiv φ R) =
      d.idem φ R * (Z₁.value φ R).submatrix id ((Mark.pushIso f b).colEquiv φ R) *
        b.idem φ R := by
    have h := L.sandwich_submatrix (Mark.pushIso f b) (Mark.Iso.refl d) (Z₁.value φ R)
    rw [Mark.Iso.colEquiv_refl, Equiv.coe_refl, ← L.cobMatrix_eq Z₁] at h
    exact h
  obtain ⟨Z₀', hZ₀'⟩ := L.exists_value_eq_pow_mul Z₀ 3
  obtain ⟨Z, hZ⟩ := L.glue D Z₀' Z₁
  rw [← Matrix.mul_assoc, hact, hd, L.cobMatrix_eq Z, L.sandwich_submatrix, hZ, hZ₀',
    L.cobMatrix_eq Z₀]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (b.idem φ R), L.idem_mul_idem, Mark.idem,
    ← Matrix.mul_assoc (b.collarValue φ R ^ 2), ← pow_add]
  rfl

end TransportLaws

end HQFT.StateSum

end
