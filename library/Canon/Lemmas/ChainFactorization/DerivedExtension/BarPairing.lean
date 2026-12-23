/-
Pairings into the levels of the bar resolution.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.BarLevels

/-!
# Pairings into the levels of the bar resolution

A pairing of two modules into the sum of the levels that is natural for symmetries extends
uniquely to a pairing of the modules induced from them that is natural for all morphisms,
`(g ⊗ x, g' ⊗ y) ↦ (-1) ^ (|x| |g'|) (g ⊗ g') e (x, y)`.

* `SymmHom`, `SymmPairing`: maps and pairings natural for symmetries.
* `extendPairing`, `extendPairing_symmUnit`: the extension.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- Chain maps of degree zero between modules, natural for symmetries. -/
structure SymmHom (L L' : LeftModule.{u, u, u, u} R A) where
  /-- The components. -/
  app : ∀ a : A, L.obj a →ₗ[R] L'.obj a
  app_mem : ∀ {a : A} {p : ℤ} {x : L.obj a}, x ∈ L.deg a p → app a x ∈ L'.deg a p
  d_app : ∀ {a : A} (x : L.obj a), app a (L.d a x) = L'.d a (app a x)
  app_act : ∀ {a a' : A} {φ : a ⟶ a'}, Symm φ → ∀ x : L.obj a,
    app a' (L.act φ x) = L'.act φ (app a x)

variable (M L L' : LeftModule.{u, u, u, u} R A)

/-- Pairings of two modules into the sum of the levels, natural for symmetries. -/
structure SymmPairing where
  /-- The components. -/
  app : ∀ a a' : A, L.obj a →ₗ[R] L'.obj a' →ₗ[R] (levelSum M (tensorObj a a')).carrier
  app_mem : ∀ {a a' : A} {p q : ℤ} {x : L.obj a} {y : L'.obj a'},
    x ∈ L.deg a p → y ∈ L'.deg a' q → app a a' x y ∈ (levelSum M (tensorObj a a')).deg (p + q)
  d_app : ∀ {a a' : A} {p : ℤ} {x : L.obj a} (y : L'.obj a'), x ∈ L.deg a p →
    (levelSum M _).d (app a a' x y) =
      app a a' (L.d a x) y + koszul R p • app a a' x (L'.d a' y)
  app_left : ∀ {a a' : A} (c : A) {φ : a ⟶ a'}, Symm φ → ∀ (x : L.obj a) (y : L'.obj c),
    app a' c (L.act φ x) y = levelAct M _ _ (tensorHom φ (𝟙 c)) (app a c x y)
  app_right : ∀ {a a' : A} (c : A) {φ : a ⟶ a'}, Symm φ → ∀ (x : L.obj c) (y : L'.obj a),
    app c a' x (L'.act φ y) = levelAct M _ _ (tensorHom (𝟙 c) φ) (app c a x y)

variable {M L L'}

/-- Precomposition of a pairing. -/
def SymmPairing.precomp {L₁ L₁' : LeftModule.{u, u, u, u} R A} (e : SymmPairing M L L')
    (k : SymmHom L₁ L) (k' : SymmHom L₁' L') : SymmPairing M L₁ L₁' where
  app a a' := ((e.app a a').comp (k.app a)).compl₂ (k'.app a')
  app_mem hx hy := e.app_mem (k.app_mem hx) (k'.app_mem hy)
  d_app {a a' p x} y hx := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
    rw [e.d_app _ (k.app_mem hx), k.d_app, k'.d_app]
  app_left c φ hφ x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
    rw [k.app_act hφ, e.app_left c hφ]
  app_right c φ hφ x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
    rw [k'.app_act hφ, e.app_right c hφ]

/-- The sum of two pairings. -/
def SymmPairing.add (e e' : SymmPairing M L L') : SymmPairing M L L' where
  app a a' := e.app a a' + e'.app a a'
  app_mem hx hy := add_mem (e.app_mem hx hy) (e'.app_mem hx hy)
  d_app y hx := by
    simp only [LinearMap.add_apply, map_add, e.d_app y hx, e'.d_app y hx, smul_add]
    abel
  app_left c φ hφ x y := by
    simp only [LinearMap.add_apply, map_add, e.app_left c hφ, e'.app_left c hφ]
  app_right c φ hφ x y := by
    simp only [LinearMap.add_apply, map_add, e.app_right c hφ, e'.app_right c hφ]

/-- A multiple of a pairing. -/
def SymmPairing.smul (t : R) (e : SymmPairing M L L') : SymmPairing M L L' where
  app a a' := t • e.app a a'
  app_mem hx hy := Submodule.smul_mem _ t (e.app_mem hx hy)
  d_app y hx := by
    simp only [LinearMap.smul_apply, map_smul, e.d_app y hx, smul_add, smul_comm t]
  app_left c φ hφ x y := by simp only [LinearMap.smul_apply, map_smul, e.app_left c hφ]
  app_right c φ hφ x y := by simp only [LinearMap.smul_apply, map_smul, e.app_right c hφ]

/-- A pairing followed by the extra degeneracy. -/
def SymmPairing.raise (e : SymmPairing M L L') : SymmPairing M L L' where
  app a a' := (e.app a a').compr₂ (levelRaise M _)
  app_mem hx hy := levelRaise_mem M (e.app_mem hx hy)
  d_app y hx := by
    simp only [LinearMap.compr₂_apply]
    rw [← levelRaise_d, e.d_app y hx, map_add, map_smul]
  app_left c φ hφ x y := by
    simp only [LinearMap.compr₂_apply]
    rw [e.app_left c hφ, levelRaise_act M (hφ.whiskerRight c)]
  app_right c φ hφ x y := by
    simp only [LinearMap.compr₂_apply]
    rw [e.app_right c hφ, levelRaise_act M (hφ.whiskerLeft c)]

variable (M) in
/-- The pairing of `M`, in the lowest level. -/
def basePairing : SymmPairing M M M where
  app a a' := ((TensorProduct.mk R _ _).compr₂ (M.μ a a')).compr₂ (levelBase M _)
  app_mem hx hy := levelBase_mem M (M.μ_mem hx hy)
  d_app y hx := by
    simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply]
    rw [← levelBase_d, M.d_μ y hx, map_add, negOnePow_smul (R := R), map_smul]
  app_left {a a'} c φ hφ x y := by
    simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply]
    refine (GComplex.ofFamily M.toComplexFamily a).induction (P := fun x =>
      levelBase M _ (M.μ a' c (M.act φ x ⊗ₜ y)) =
        levelAct M _ _ (tensorHom φ (𝟙 c)) (levelBase M _ (M.μ a c (x ⊗ₜ y)))) (by simp)
      (fun {q x} hx => ?_)
      (fun x x' h h' => by simp only [map_add, TensorProduct.add_tmul, h, h']) x
    have h := M.μ_act φ y hx (id_mem c)
    rw [M.act_id, mul_zero, Int.negOnePow_zero, one_smul] at h
    rw [h, levelBase_act M (hφ.whiskerRight c)]
  app_right {a a'} c φ hφ x y := by
    simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply]
    refine (GComplex.ofFamily M.toComplexFamily c).induction (P := fun x =>
      levelBase M _ (M.μ c a' (x ⊗ₜ M.act φ y)) =
        levelAct M _ _ (tensorHom (𝟙 c) φ) (levelBase M _ (M.μ c a (x ⊗ₜ y)))) (by simp)
      (fun {q x} hx => ?_)
      (fun x x' h h' => by simp only [map_add, TensorProduct.add_tmul, h, h']) x
    have h := M.μ_act (φ := 𝟙 c) y hx hφ.closed.1
    rw [M.act_id, mul_zero, Int.negOnePow_zero, one_smul] at h
    rw [h, levelBase_act M (hφ.whiskerLeft c)]

variable (e : SymmPairing M L L')

/-- The extension, without the sign. -/
def extendBase (b b' a a' : A) : (a ⟶ b) →ₗ[R] (a' ⟶ b') →ₗ[R]
    L.obj a ⊗[R] L'.obj a' →ₗ[R] (levelSum M (tensorObj b b')).carrier :=
  LinearMap.mk₂ R
    (fun g g' => levelAct M _ _ (tensorHom g g') ∘ₗ TensorProduct.lift (e.app a a'))
    (fun g g' h => by simp [LinearMap.add_comp])
    (fun c g h => by simp [LinearMap.smul_comp])
    (fun g h h' => by simp [LinearMap.add_comp])
    (fun c g h => by simp [LinearMap.smul_comp])

/-- The signed extension on two summands. -/
def extendSummand (b b' a a' : A) (g : a ⟶ b) :
    L.obj a →ₗ[R] (a' ⟶ b') →ₗ[R] L'.obj a' →ₗ[R] (levelSum M (tensorObj b b')).carrier :=
  LinearMap.mk₂ R
    (fun x g' => (extendBase e b b' a a' g g') ∘ₗ
        TensorProduct.mk R _ _ (evenPart (ofFamily L.toComplexFamily a) x) +
      (extendBase e b b' a a' g ((GComplex.hom a' b').sign g')) ∘ₗ
        TensorProduct.mk R _ _ (oddPart (ofFamily L.toComplexFamily a) x))
    (fun x x' g' => LinearMap.ext fun y => by
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_add]
      abel)
    (fun c x g' => LinearMap.ext fun y => by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.comp_smul, smul_add])
    (fun x g' h' => LinearMap.ext fun y => by
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
      abel)
    (fun c x g' => LinearMap.ext fun y => by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        smul_add])

theorem extendSummand_apply {b b' a a' : A} (g : a ⟶ b) {g' : a' ⟶ b'} {q p' : ℤ}
    {x : L.obj a} (hx : x ∈ L.deg a q) (hg' : g' ∈ homDeg _ _ p') (y : L'.obj a') :
    extendSummand e b b' a a' g x g' y = koszul R (q * p') •
      levelAct M _ _ (tensorHom g g') (e.app a a' x y) := by
  simp only [extendSummand, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
    evenPart, oddPart, scale_apply (ofFamily L.toComplexFamily a) _ hx,
    sign_apply (GComplex.hom a' b') hg', extendBase, map_smul]
  by_cases h : Even q
  · rw [if_pos h, if_pos h, koszul_congr (m := q * p') (n := 0)
      (by simpa using h.mul_right p')]
    simp [koszul]
  · rw [if_neg h, if_neg h, koszul_congr (R := R) (m := q * p')
      (n := p') (by
        rw [Int.not_even_iff_odd] at h
        rw [show q * p' - p' = (q - 1) * p' by ring]
        exact (h.sub_odd odd_one).mul_right p')]
    simp

/-- The extension respects the symmetries in the second factor. -/
theorem extendSummand_rel {b b' a a' c : A} (g : a ⟶ b) (x : L.obj a) (φ : a' ⟶ c)
    (hφ : Symm φ) (g' : c ⟶ b') (y : L'.obj a') :
    extendSummand e b b' a a' g x (φ ≫ g') y =
      extendSummand e b b' a c g x g' (L'.act φ y) := by
  refine (ofFamily L.toComplexFamily a).induction (P := fun x =>
    extendSummand e b b' a a' g x (φ ≫ g') y =
      extendSummand e b b' a c g x g' (L'.act φ y)) (by simp) (fun {q x} hx => ?_)
    (fun x x' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
  refine (GComplex.hom c b').induction (P := fun g' =>
    extendSummand e b b' a a' g x (φ ≫ g') y =
      extendSummand e b b' a c g x g' (L'.act φ y)) (by simp) (fun {p g'} hg' => ?_)
    (fun x x' h h' => by simp only [Preadditive.comp_add, map_add, LinearMap.add_apply, h, h']) g'
  rw [extendSummand_apply e g hx (comp_mem hφ.closed.1 hg'), extendSummand_apply e g hx hg',
    e.app_right a hφ, ← levelAct_comp, zero_add]
  congr 1
  rw [Splitting.tensorHom_comp_zero _ _ (id_mem _), Category.id_comp]

/-- The extension with a fixed first pair. -/
def extendRightApply (b b' a : A) (g : a ⟶ b) (x : L.obj a) :
    (symmInduced L').obj b' →ₗ[R] (levelSum M (tensorObj b b')).carrier :=
  symmDesc (fun a' => extendSummand e b b' a a' g x)
    fun φ hφ g' y => extendSummand_rel e g x φ hφ g' y

theorem extendRightApply_class {b b' a : A} (g : a ⟶ b) (x : L.obj a) {a' : A} (g' : a' ⟶ b')
    (y : L'.obj a') :
    extendRightApply e b b' a g x (symmClass L' b' a' g' y) =
      extendSummand e b b' a a' g x g' y :=
  symmDesc_class (fun a' => extendSummand e b b' a a' g x)
    (fun {_ _} φ hφ g' y => extendSummand_rel e g x φ hφ g' y) g' y

/-- The extension, linear in the first pair. -/
def extendRight (b b' a : A) : (a ⟶ b) →ₗ[R] L.obj a →ₗ[R]
    (symmInduced L').obj b' →ₗ[R] (levelSum M (tensorObj b b')).carrier :=
  LinearMap.mk₂ R (extendRightApply e b b' a)
    (fun g g' x => symmInduced_ext L' fun a' g'' y => by
      simp only [LinearMap.add_apply, extendRightApply_class, extendSummand, LinearMap.mk₂_apply,
        map_add, LinearMap.comp_apply]
      abel)
    (fun c g x => symmInduced_ext L' fun a' g'' y => by
      simp only [LinearMap.smul_apply, extendRightApply_class, extendSummand, LinearMap.mk₂_apply,
        map_smul, LinearMap.add_apply, LinearMap.comp_apply, smul_add])
    (fun g x x' => symmInduced_ext L' fun a' g'' y => by
      simp only [LinearMap.add_apply, extendRightApply_class, map_add])
    (fun c g x => symmInduced_ext L' fun a' g'' y => by
      simp only [LinearMap.smul_apply, extendRightApply_class, map_smul])

theorem extendRight_class {b b' a a' : A} (g : a ⟶ b) {g' : a' ⟶ b'} {q p' : ℤ}
    {x : L.obj a} (hx : x ∈ L.deg a q) (hg' : g' ∈ homDeg _ _ p') (y : L'.obj a') :
    extendRight e b b' a g x (symmClass L' b' a' g' y) = koszul R (q * p') •
      levelAct M _ _ (tensorHom g g') (e.app a a' x y) := by
  rw [extendRight, LinearMap.mk₂_apply, extendRightApply_class, extendSummand_apply e g hx hg']

/-- The extension respects the symmetries in the first factor. -/
theorem extendRight_rel {b b' a c : A} (φ : a ⟶ c) (hφ : Symm φ) (g : c ⟶ b) (x : L.obj a) :
    extendRight e b b' a (φ ≫ g) x = extendRight e b b' c g (L.act φ x) := by
  refine symmInduced_ext L' fun a' g' y => ?_
  refine (ofFamily L.toComplexFamily a).induction (P := fun x =>
    extendRight e b b' a (φ ≫ g) x (symmClass L' b' a' g' y) =
      extendRight e b b' c g (L.act φ x) (symmClass L' b' a' g' y)) (by simp)
    (fun {q x} hx => ?_) (fun x x' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
  refine (GComplex.hom a' b').induction (P := fun g' =>
    extendRight e b b' a (φ ≫ g) x (symmClass L' b' a' g' y) =
      extendRight e b b' c g (L.act φ x) (symmClass L' b' a' g' y)) (by simp)
    (fun {p' g'} hg' => ?_)
    (fun x x' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) g'
  have hx' : L.act φ x ∈ L.deg c q := by simpa using L.act_mem hφ.closed.1 hx
  rw [extendRight_class e _ hx hg', extendRight_class e _ hx' hg', e.app_left a' hφ,
    ← levelAct_comp, Splitting.tensorHom_comp_zero _ _ hφ.closed.1, Category.id_comp]

/-- The extension of a pairing. -/
def extendApp (b b' : A) : (symmInduced L).obj b →ₗ[R] (symmInduced L').obj b' →ₗ[R]
    (levelSum M (tensorObj b b')).carrier :=
  symmDesc (N := (symmInduced L').obj b' →ₗ[R] (levelSum M (tensorObj b b')).carrier)
    (fun a => extendRight e b b' a) fun φ hφ g x => extendRight_rel e φ hφ g x

theorem extendApp_class {b b' a a' : A} (g : a ⟶ b) {g' : a' ⟶ b'} {q p' : ℤ}
    {x : L.obj a} (hx : x ∈ L.deg a q) (hg' : g' ∈ homDeg _ _ p') (y : L'.obj a') :
    extendApp e b b' (symmClass L b a g x) (symmClass L' b' a' g' y) = koszul R (q * p') •
      levelAct M _ _ (tensorHom g g') (e.app a a' x y) := by
  unfold extendApp
  rw [symmDesc_class (N := (symmInduced L').obj b' →ₗ[R] (levelSum M (tensorObj b b')).carrier)
    (fun a => extendRight e b b' a) (fun {_ _} φ hφ g x => extendRight_rel e φ hφ g x),
    extendRight_class e g hx hg']

/-- A submodule with the classes of pairs of degree `n` contains all elements of degree `n`. -/
theorem symmInduced_deg_le {N : LeftModule.{u, u, u, u} R A} {b : A} {n : ℤ}
    {S : Submodule R ((symmInduced N).obj b)}
    (h : ∀ {a : A} {p q : ℤ} {g : a ⟶ b} {x : N.obj a}, g ∈ homDeg a b p → x ∈ N.deg a q →
      p + q = n → symmClass N b a g x ∈ S) : (symmInduced N).deg b n ≤ S :=
  inducedComplex_deg_le (DGSymmetricMonoidalFunctor.id R A) (symmetries R A) N b
    (fun hg hx hn => h hg hx hn)

theorem extendApp_act {b b' c c' : A} {m r : ℤ} (φ : b ⟶ c) {ψ : b' ⟶ c'}
    {X : (symmInduced L).obj b} (Y : (symmInduced L').obj b')
    (hX : X ∈ (symmInduced L).deg b m) (hψ : ψ ∈ homDeg b' c' r) :
    extendApp e c c' ((symmInduced L).act φ X) ((symmInduced L').act ψ Y) =
      koszul R (m * r) • levelAct M _ _ (tensorHom φ ψ) (extendApp e b b' X Y) := by
  refine symmInduced_deg_le (S := LinearMap.eqLocus
    ((extendApp e c c').flip ((symmInduced L').act ψ Y) ∘ₗ (symmInduced L).act φ)
    (koszul R (m * r) • (levelAct M _ _ (tensorHom φ ψ) ∘ₗ (extendApp e b b').flip Y)))
    (fun {a p q g x} hg hx hpq => ?_) hX
  refine symmInduced_induction (b := b') (P := fun Y =>
      extendApp e c c' ((symmInduced L).act φ (symmClass L b a g x))
        ((symmInduced L').act ψ Y) =
    koszul R (m * r) • levelAct M _ _ (tensorHom φ ψ)
      (extendApp e b b' (symmClass L b a g x) Y)) (by simp)
    (fun {a' p' q' g' y} hg' hy => ?_) (fun s t h h' => by simp only [map_add, h, h', smul_add]) Y
  rw [symmInduced_act_class, symmInduced_act_class, extendApp_class e _ hx (comp_mem hg' hψ),
    extendApp_class e g hx hg', map_smul, ← levelAct_comp,
    tensorHom_comp φ g' hg hψ, negOnePow_smul (R := R), map_smul, LinearMap.smul_apply, smul_smul,
    smul_smul, ← koszul_add, ← koszul_add]
  subst hpq
  congr 1
  exact koszul_congr ⟨-(p * r), by ring⟩

theorem extendApp_mem {b b' : A} {m n : ℤ} {X : (symmInduced L).obj b}
    {Y : (symmInduced L').obj b'} (hX : X ∈ (symmInduced L).deg b m)
    (hY : Y ∈ (symmInduced L').deg b' n) :
    extendApp e b b' X Y ∈ (levelSum M (tensorObj b b')).deg (m + n) := by
  refine symmInduced_deg_le (S := Submodule.comap ((extendApp e b b').flip Y)
    ((levelSum M (tensorObj b b')).deg (m + n))) (fun {a p q g x} hg hx hpq => ?_) hX
  refine symmInduced_deg_le (S := Submodule.comap (extendApp e b b' (symmClass L b a g x))
    ((levelSum M (tensorObj b b')).deg (m + n))) (fun {a' p' q' g' y} hg' hy hpq' => ?_) hY
  rw [Submodule.mem_comap, extendApp_class e g hx hg',
    show m + n = (q + q') + (p + p') by rw [← hpq, ← hpq']; ring]
  exact Submodule.smul_mem _ _ (levelAct_mem M (tensorHom_mem hg hg') (e.app_mem hx hy))

theorem d_extendApp {b b' : A} {m : ℤ} {X : (symmInduced L).obj b}
    (Y : (symmInduced L').obj b') (hX : X ∈ (symmInduced L).deg b m) :
    (levelSum M _).d (extendApp e b b' X Y) =
      extendApp e b b' ((symmInduced L).d b X) Y +
        koszul R m • extendApp e b b' X ((symmInduced L').d b' Y) := by
  refine symmInduced_deg_le (S := LinearMap.eqLocus
    ((levelSum M _).d ∘ₗ (extendApp e b b').flip Y)
    ((extendApp e b b').flip Y ∘ₗ (symmInduced L).d b +
      koszul R m • (extendApp e b b').flip ((symmInduced L').d b' Y)))
    (fun {a p q g x} hg hx hpq => ?_) hX
  refine symmInduced_induction (b := b') (P := fun Y => (levelSum M _).d
      (extendApp e b b' (symmClass L b a g x) Y) =
    extendApp e b b' ((symmInduced L).d b (symmClass L b a g x)) Y +
      koszul R m • extendApp e b b' (symmClass L b a g x) ((symmInduced L').d b' Y)) (by simp)
    (fun {a' p' q' g' y} hg' hy => ?_)
    (fun s t h h' => by simp only [map_add, h, h', smul_add]; abel) Y
  rw [extendApp_class e g hx hg', map_smul, d_levelAct M (tensorHom_mem hg hg'),
    d_tensorHom _ hg, e.d_app y hx, symmInduced_d_class hg, symmInduced_d_class hg']
  simp only [negOnePow_smul (R := R), map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, extendApp_class e (ChainDGCategory.d _ _ g) hx hg',
    extendApp_class e g (L.d_mem hx) hg', extendApp_class e g hx (ChainDGCategory.d_mem hg'),
    extendApp_class e g hx hg', smul_add, smul_smul]
  subst hpq
  simp only [← koszul_add]
  rw [koszul_congr (R := R) (m := q * p' + p) (n := p + q + (q * (p' - 1)))
      ⟨0, by ring⟩,
    koszul_congr (R := R) (m := q * p' + (p + p')) (n := p + (q - 1) * p')
      ⟨p', by ring⟩,
    koszul_congr (R := R) (m := q * p' + (p + p' + q)) (n := p + q + (p' + q * p'))
      ⟨0, by ring⟩]
  abel

/-- **The extension**, again natural for symmetries. -/
def extendPairing : SymmPairing M (symmInduced L) (symmInduced L') where
  app := extendApp e
  app_mem := extendApp_mem e
  d_app Y hX := d_extendApp e Y hX
  app_left {a a'} c φ hφ X Y := by
    refine (GComplex.ofFamily (symmInduced L).toComplexFamily a).induction (P := fun X =>
      extendApp e a' c ((symmInduced L).act φ X) Y =
        levelAct M _ _ (tensorHom φ (𝟙 c)) (extendApp e a c X Y)) (by simp) (fun {m X} hX => ?_)
      (fun s t h h' => by simp only [map_add, LinearMap.add_apply, h, h']) X
    have h := extendApp_act e φ Y hX (id_mem c)
    rwa [(symmInduced L').act_id, mul_zero,
      show koszul R 0 = 1 by simp [koszul], one_smul] at h
  app_right {a a'} c φ hφ X Y := by
    refine (GComplex.ofFamily (symmInduced L).toComplexFamily c).induction (P := fun X =>
      extendApp e c a' X ((symmInduced L').act φ Y) =
        levelAct M _ _ (tensorHom (𝟙 c) φ) (extendApp e c a X Y)) (by simp) (fun {m X} hX => ?_)
      (fun s t h h' => by simp only [map_add, LinearMap.add_apply, h, h']) X
    have h := extendApp_act e (𝟙 c) Y hX hφ.closed.1
    rwa [(symmInduced L).act_id, mul_zero,
      show koszul R 0 = 1 by simp [koszul], one_smul] at h

/-- On units the extension is the pairing. -/
theorem extendPairing_symmUnit {a a' : A} (x : L.obj a) (y : L'.obj a') :
    (extendPairing e).app a a' (symmUnit L a x) (symmUnit L' a' y) = e.app a a' x y := by
  refine (GComplex.ofFamily L.toComplexFamily a).induction (P := fun x =>
    (extendPairing e).app a a' (symmUnit L a x) (symmUnit L' a' y) = e.app a a' x y) (by simp)
    (fun {q x} hx => ?_) (fun s t h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
  show extendApp e a a' (symmClass L a a (𝟙 a) x) (symmClass L' a' a' (𝟙 a') y) = _
  rw [extendApp_class e _ hx (id_mem a'), mul_zero, tensorHom_id, levelAct_id]
  simp [koszul]

end ChainFactorization.DerivedExtension
