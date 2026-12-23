import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.CompactOpen

/-!
# Homotopy colimits of orthogonal spectra

The homotopy colimit of a diagram `D : J ⥤ OrthogonalSpectrum`, taken level by level: level `n`
is glued from a point and the spaces `Δᵏ × D(c 0)ₙ` for all chains `c : [k] → J`, where
`(c, θ_* t, x)` is identified with `(c ∘ θ, t, D(c 0 → c (θ 0)) x)` and all base points with the
added point. The orthogonal groups and the spheres act on the last coordinate.
-/

open CategoryTheory OnePoint

universe u

namespace ComplementaryLemmas

variable {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace spectrumHocolim

/-- The pieces of level `n`: a point, and `Δᵏ × D(c 0)ₙ` for each chain `c : [k] → J`. -/
abbrev Pieces (D : J ⥤ OrthogonalSpectrum.{u}) (n : ℕ) : Type u :=
  PUnit.{u + 1} ⊕ Σ c : (Σ k : ℕ, ComposableArrows J k),
    stdSimplex ℝ (Fin (c.1 + 1)) × (D.obj (c.2.obj 0)).X n

/-- The identifications of level `n`: along monotone maps of simplices, and of base points. -/
def Rel (D : J ⥤ OrthogonalSpectrum.{u}) (n : ℕ) (p q : Pieces D n) : Prop :=
  (∃ (m k : ℕ) (θ : Fin (m + 1) →o Fin (k + 1)) (c : ComposableArrows J k)
    (t : stdSimplex ℝ (Fin (m + 1))) (x : (D.obj (c.obj 0)).X n),
    p = .inr ⟨⟨k, c⟩, stdSimplex.map θ t, x⟩ ∧ q = .inr ⟨⟨m, θ.monotone.functor ⋙ c⟩, t,
      (D.map (c.map (homOfLE (Fin.zero_le (θ 0))))).f n x⟩) ∨
  ∃ (k : ℕ) (c : ComposableArrows J k) (t : stdSimplex ℝ (Fin (k + 1))),
    p = .inr ⟨⟨k, c⟩, t, (D.obj (c.obj 0)).base n⟩ ∧ q = .inl PUnit.unit

/-- Level `n` of the homotopy colimit. -/
def Level (D : J ⥤ OrthogonalSpectrum.{u}) (n : ℕ) : Type u := Quot (Rel D n)

instance (D : J ⥤ OrthogonalSpectrum.{u}) (n : ℕ) : TopologicalSpace (Level D n) :=
  inferInstanceAs (TopologicalSpace (Quot (Rel D n)))

namespace Level

variable {D : J ⥤ OrthogonalSpectrum.{u}} {n : ℕ}

/-- The base point. -/
def pt : Level D n := Quot.mk _ (.inl PUnit.unit)

/-- The class of `(c, t, x)`. -/
def mk {k : ℕ} (c : ComposableArrows J k) (t : stdSimplex ℝ (Fin (k + 1)))
    (x : (D.obj (c.obj 0)).X n) : Level D n := Quot.mk _ (.inr ⟨⟨k, c⟩, t, x⟩)

theorem mk_simplex {m k : ℕ} (θ : Fin (m + 1) →o Fin (k + 1)) (c : ComposableArrows J k)
    (t : stdSimplex ℝ (Fin (m + 1))) (x : (D.obj (c.obj 0)).X n) :
    mk c (stdSimplex.map θ t) x = mk (D := D) (θ.monotone.functor ⋙ c) t
      ((D.map (c.map (homOfLE (Fin.zero_le (θ 0))))).f n x) :=
  Quot.sound (.inl ⟨m, k, θ, c, t, x, rfl, rfl⟩)

theorem mk_base {k : ℕ} (c : ComposableArrows J k) (t : stdSimplex ℝ (Fin (k + 1))) :
    mk c t ((D.obj (c.obj 0)).base n) = pt :=
  Quot.sound (.inr ⟨k, c, t, rfl, rfl⟩)

theorem ind {motive : Level D n → Prop} (h₀ : motive pt)
    (h : ∀ (k : ℕ) (c : ComposableArrows J k) t x, motive (mk c t x)) (z : Level D n) :
    motive z :=
  Quot.ind (by rintro (⟨⟩ | ⟨⟨k, c⟩, t, x⟩) <;> [exact h₀; exact h k c t x]) z

theorem continuous_mk {k : ℕ} (c : ComposableArrows J k) :
    Continuous fun p : stdSimplex ℝ (Fin (k + 1)) × (D.obj (c.obj 0)).X n =>
      mk (D := D) c p.1 p.2 :=
  continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk (σ := fun c :
    (Σ k : ℕ, ComposableArrows J k) => stdSimplex ℝ (Fin (c.1 + 1)) × (D.obj (c.2.obj 0)).X n)
    (i := ⟨k, c⟩)))

/-- A map out of a level. -/
def lift {Z : Type*} (f : ∀ (k : ℕ) (c : ComposableArrows J k), stdSimplex ℝ (Fin (k + 1)) →
      (D.obj (c.obj 0)).X n → Z) (z : Z)
    (hf : ∀ (m k : ℕ) (θ : Fin (m + 1) →o Fin (k + 1)) (c : ComposableArrows J k) t x,
      f k c (stdSimplex.map θ t) x = f m (θ.monotone.functor ⋙ c) t
        ((D.map (c.map (homOfLE (Fin.zero_le _)))).f n x))
    (hz : ∀ (k : ℕ) (c : ComposableArrows J k) t, f k c t ((D.obj (c.obj 0)).base n) = z) :
    Level D n → Z :=
  Quot.lift (Sum.elim (fun _ => z) fun p => f p.1.1 p.1.2 p.2.1 p.2.2) fun _ _ h => by
    obtain ⟨m, k, θ, c, t, x, rfl, rfl⟩ | ⟨k, c, t, rfl, rfl⟩ := h
    · exact hf m k θ c t x
    · exact hz k c t

variable {E : K ⥤ OrthogonalSpectrum.{u}} {m : ℕ}

/-- The map of levels induced by a natural family of based maps. -/
def map (α : J ⥤ K) (g : ∀ j, (D.obj j).X n → (E.obj (α.obj j)).X m)
    (hg : ∀ (i j : J) (a : i ⟶ j) x,
      g j ((D.map a).f n x) = (E.map (α.map a)).f m (g i x))
    (hb : ∀ j, g j ((D.obj j).base n) = (E.obj (α.obj j)).base m) : Level D n → Level E m :=
  lift (fun _ c t x => mk (c ⋙ α) t (g _ x)) pt
    (fun _ _ θ c t x => (mk_simplex θ (c ⋙ α) t _).trans
      (congrArg (mk (D := E) (θ.monotone.functor ⋙ c ⋙ α) t) (hg _ _ _ x).symm))
    fun _ c t => (congrArg (mk (D := E) (c ⋙ α) t) (hb _)).trans (mk_base _ t)

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map out of a level times a locally compact space is continuous if it is so on the added
point and on every piece. -/
theorem continuous_prod [LocallyCompactSpace Y] {f : Level D n × Y → Z}
    (h₀ : Continuous fun y => f (pt, y))
    (h : ∀ (k : ℕ) (c : ComposableArrows J k),
      Continuous fun p : (stdSimplex ℝ (Fin (k + 1)) × (D.obj (c.obj 0)).X n) × Y =>
        f (mk c p.1.1 p.1.2, p.2)) : Continuous f := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  refine (Homeomorph.sumProdDistrib.symm.comp_continuous_iff').1 (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · exact h₀.comp continuous_snd
  · refine (Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff').1 (continuous_sigma ?_)
    rintro ⟨k, c⟩
    exact h k c

/-- The same with the factors exchanged. -/
theorem continuous_prod' [LocallyCompactSpace Y] {f : Y × Level D n → Z}
    (h₀ : Continuous fun y => f (y, pt))
    (h : ∀ (k : ℕ) (c : ComposableArrows J k),
      Continuous fun p : Y × (stdSimplex ℝ (Fin (k + 1)) × (D.obj (c.obj 0)).X n) =>
        f (p.1, mk c p.2.1 p.2.2)) : Continuous f :=
  (continuous_prod (f := f ∘ Prod.swap) h₀ fun k c => (h k c).comp continuous_swap).comp
    continuous_swap

theorem continuous_of_mk {f : Level D n → Z}
    (h : ∀ (k : ℕ) (c : ComposableArrows J k),
      Continuous fun p : stdSimplex ℝ (Fin (k + 1)) × (D.obj (c.obj 0)).X n =>
        f (mk c p.1 p.2)) : Continuous f := by
  refine isQuotientMap_quot_mk.continuous_iff.2 (continuous_sum_dom.2
    ⟨continuous_of_const fun _ _ => rfl, continuous_sigma ?_⟩)
  rintro ⟨k, c⟩
  exact h k c

end Level

end spectrumHocolim

open spectrumHocolim

/-- The orthogonal group is locally compact. -/
theorem locallyCompactSpace_orthogonalGroup (n : ℕ) :
    LocallyCompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  haveI : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  isClosed_unitary (R := Matrix (Fin n) (Fin n) ℝ)
    |>.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The homotopy colimit of a diagram of orthogonal spectra: at each level the homotopy colimit of
the diagram of spaces, by the formula of Bousfield and Kan, with all base points identified.

See more: nikolaus-scholze-tc p.164 -/
def spectrumHocolim (D : J ⥤ OrthogonalSpectrum.{u}) : OrthogonalSpectrum.{u} where
  X := Level D
  base _ := Level.pt
  act n A := Level.map (𝟭 J) (fun j => (D.obj j).act n A)
    (fun _ _ a x => ((D.map a).f_act n A x).symm) fun j => (D.obj j).act_base n A
  σ n m k h z v := Level.map (𝟭 J) (fun j x => (D.obj j).σ n m k h x v)
    (fun _ _ a x => ((D.map a).f_σ n m k h x v).symm) (fun j => (D.obj j).σ_base n m k h v) z
  act_one n := Level.ind rfl fun _ c t x => congrArg (Level.mk (D := D) c t) ((D.obj _).act_one n x)
  act_mul n A B := Level.ind rfl fun _ c t x =>
    congrArg (Level.mk (D := D) c t) ((D.obj _).act_mul n A B x)
  act_base _ _ := rfl
  continuous_act n := by
    have := locallyCompactSpace_orthogonalGroup n
    refine Level.continuous_prod' continuous_const fun k c => ?_
    exact (Level.continuous_mk c).comp ((continuous_fst.comp continuous_snd).prodMk
      (((D.obj (c.obj 0)).continuous_act n).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  continuous_σ n m k h := by
    refine Level.continuous_prod continuous_const fun l c => ?_
    exact (Level.continuous_mk c).comp ((continuous_fst.comp continuous_fst).prodMk
      (((D.obj (c.obj 0)).continuous_σ n m k h).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  σ_base _ _ _ _ _ := rfl
  σ_infty n m k h := Level.ind rfl fun _ c t x =>
    (congrArg (Level.mk (D := D) c t) ((D.obj _).σ_infty n m k h x)).trans (Level.mk_base c t)
  σ_zero n := Level.ind rfl fun _ c t x =>
    congrArg (Level.mk (D := D) c t) ((D.obj _).σ_zero n x)
  σ_assoc n m p k l h₁ h₂ z a b := by
    induction z using Level.ind with
    | h₀ => rfl
    | h _ c t x =>
      exact congrArg (Level.mk (D := D) c t) ((D.obj _).σ_assoc n m p k l h₁ h₂ x a b)
  σ_equivariant n m k h A B C hC z v := by
    induction z using Level.ind with
    | h₀ => rfl
    | h _ c t x =>
      exact congrArg (Level.mk (D := D) c t) ((D.obj _).σ_equivariant n m k h A B C hC x v)

namespace spectrumHocolim

variable {D : J ⥤ OrthogonalSpectrum.{u}} {E : K ⥤ OrthogonalSpectrum.{u}}

/-- The class of a point `x` of level `n` of `D (c 0)` and a point `t` of the simplex of the
chain `c`. -/
def mk {n k : ℕ} (c : ComposableArrows J k) (t : stdSimplex ℝ (Fin (k + 1)))
    (x : (D.obj (c.obj 0)).X n) : (spectrumHocolim D).X n := Level.mk c t x

theorem mk_simplex {n m k : ℕ} (θ : Fin (m + 1) →o Fin (k + 1)) (c : ComposableArrows J k)
    (t : stdSimplex ℝ (Fin (m + 1))) (x : (D.obj (c.obj 0)).X n) :
    mk c (stdSimplex.map θ t) x = mk (D := D) (θ.monotone.functor ⋙ c) t
      ((D.map (c.map (homOfLE (Fin.zero_le (θ 0))))).f n x) :=
  Level.mk_simplex θ c t x

theorem mk_base {n k : ℕ} (c : ComposableArrows J k) (t : stdSimplex ℝ (Fin (k + 1))) :
    mk c t ((D.obj (c.obj 0)).base n) = (spectrumHocolim D).base n :=
  Level.mk_base c t

theorem act_mk {n k : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (c : ComposableArrows J k)
    (t : stdSimplex ℝ (Fin (k + 1))) (x : (D.obj (c.obj 0)).X n) :
    (spectrumHocolim D).act n A (mk c t x) = mk c t ((D.obj (c.obj 0)).act n A x) := rfl

theorem σ_mk {n m l k : ℕ} (h : n + m = l) (v : OnePoint (Fin m → ℝ)) (c : ComposableArrows J k)
    (t : stdSimplex ℝ (Fin (k + 1))) (x : (D.obj (c.obj 0)).X n) :
    (spectrumHocolim D).σ n m l h (mk c t x) v = mk c t ((D.obj (c.obj 0)).σ n m l h x v) := rfl

theorem ind {n : ℕ} {motive : (spectrumHocolim D).X n → Prop}
    (h₀ : motive ((spectrumHocolim D).base n))
    (h : ∀ (k : ℕ) (c : ComposableArrows J k) t x, motive (mk c t x))
    (z : (spectrumHocolim D).X n) : motive z :=
  Level.ind h₀ h z

section

variable {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem continuous_mk {k : ℕ} (c : ComposableArrows J k) :
    Continuous fun p : stdSimplex ℝ (Fin (k + 1)) × (D.obj (c.obj 0)).X n =>
      mk (D := D) c p.1 p.2 :=
  Level.continuous_mk c

theorem continuous_of_mk {f : (spectrumHocolim D).X n → Z}
    (h : ∀ (k : ℕ) (c : ComposableArrows J k),
      Continuous fun p : stdSimplex ℝ (Fin (k + 1)) × (D.obj (c.obj 0)).X n =>
        f (mk c p.1 p.2)) : Continuous f :=
  Level.continuous_of_mk h

/-- A map out of a level times a locally compact space is continuous if it is so on the base
point and on every piece. -/
theorem continuous_prod [LocallyCompactSpace Y] {f : (spectrumHocolim D).X n × Y → Z}
    (h₀ : Continuous fun y => f ((spectrumHocolim D).base n, y))
    (h : ∀ (k : ℕ) (c : ComposableArrows J k),
      Continuous fun p : (stdSimplex ℝ (Fin (k + 1)) × (D.obj (c.obj 0)).X n) × Y =>
        f (mk c p.1.1 p.1.2, p.2)) : Continuous f :=
  Level.continuous_prod h₀ h

/-- The same with the factors exchanged. -/
theorem continuous_prod' [LocallyCompactSpace Y] {f : Y × (spectrumHocolim D).X n → Z}
    (h₀ : Continuous fun y => f (y, (spectrumHocolim D).base n))
    (h : ∀ (k : ℕ) (c : ComposableArrows J k),
      Continuous fun p : Y × (stdSimplex ℝ (Fin (k + 1)) × (D.obj (c.obj 0)).X n) =>
        f (p.1, mk c p.2.1 p.2.2)) : Continuous f :=
  Level.continuous_prod' h₀ h

end

/-- Two maps out of a homotopy colimit agree if they agree on the classes of all points. -/
theorem hom_ext {Y : OrthogonalSpectrum.{u}} {F G : spectrumHocolim D ⟶ Y}
    (h : ∀ (n k : ℕ) (c : ComposableArrows J k) t (x : (D.obj (c.obj 0)).X n),
      F.f n (mk c t x) = G.f n (mk c t x)) : F = G := by
  have hf : F.f = G.f := funext fun n => funext fun z => by
    induction z using Level.ind with
    | h₀ => exact (F.f_base n).trans (G.f_base n).symm
    | h k c t x => exact h n k c t x
  cases F
  cases G
  cases hf
  rfl

/-- The map of homotopy colimits induced by a functor of the index categories and a natural
transformation: `(c, t, x) ↦ (α c, t, τ x)`. -/
def map (α : J ⥤ K) (τ : D ⟶ α ⋙ E) : spectrumHocolim D ⟶ spectrumHocolim E where
  f n := Level.map α (fun j => (τ.app j).f n)
    (fun _ _ a x => congrFun (congrFun (congrArg MatrixGroupSpectrum.Hom.f (τ.naturality a)) n) x)
    fun j => (τ.app j).f_base n
  continuous_f n := Level.continuous_of_mk fun _ c => (Level.continuous_mk (c ⋙ α)).comp
    (continuous_fst.prodMk (((τ.app _).continuous_f n).comp continuous_snd))
  f_base _ := rfl
  f_act n A := Level.ind rfl fun _ c t x =>
    congrArg (Level.mk (D := E) (c ⋙ α) t) ((τ.app _).f_act n A x)
  f_σ n m k h z v := by
    induction z using Level.ind with
    | h₀ => rfl
    | h _ c t x => exact congrArg (Level.mk (D := E) (c ⋙ α) t) ((τ.app _).f_σ n m k h x v)

theorem map_mk (α : J ⥤ K) (τ : D ⟶ α ⋙ E) {n k : ℕ} (c : ComposableArrows J k)
    (t : stdSimplex ℝ (Fin (k + 1))) (x : (D.obj (c.obj 0)).X n) :
    (map α τ).f n (mk c t x) = mk (D := E) (c ⋙ α) t ((τ.app (c.obj 0)).f n x) := rfl

theorem map_id : map (𝟭 J) D.leftUnitor.inv = 𝟙 (spectrumHocolim D) :=
  hom_ext fun _ _ _ _ _ => rfl

theorem map_comp {L : Type u} [SmallCategory L] {F : L ⥤ OrthogonalSpectrum.{u}} (α : J ⥤ K)
    (τ : D ⟶ α ⋙ E) (β : K ⥤ L) (υ : E ⟶ β ⋙ F) :
    map α τ ≫ map β υ = map (α ⋙ β) (τ ≫ α.whiskerLeft υ) :=
  hom_ext fun _ _ _ _ _ => rfl

/-- The map out of the homotopy colimit given by compatible maps: `(c, t, x) ↦ s x`. -/
def desc {Y : OrthogonalSpectrum.{u}} (s : D ⟶ (Functor.const J).obj Y) :
    spectrumHocolim D ⟶ Y where
  f n := Level.lift (fun _ _ _ x => (s.app _).f n x) (Y.base n)
    (fun _ _ θ c _ x => (congrFun (congrFun (congrArg MatrixGroupSpectrum.Hom.f
      (s.naturality (c.map (homOfLE (Fin.zero_le (θ 0)))))) n) x).symm)
    fun _ _ _ => (s.app _).f_base n
  continuous_f n := Level.continuous_of_mk fun _ _ => ((s.app _).continuous_f n).comp
    continuous_snd
  f_base _ := rfl
  f_act n A := Level.ind ((Y.act_base n A).symm) fun _ _ _ x => (s.app _).f_act n A x
  f_σ n m k h z v := by
    induction z using Level.ind with
    | h₀ => exact (Y.σ_base n m k h v).symm
    | h _ c t x => exact (s.app _).f_σ n m k h x v

theorem desc_mk {Y : OrthogonalSpectrum.{u}} (s : D ⟶ (Functor.const J).obj Y) {n k : ℕ}
    (c : ComposableArrows J k) (t : stdSimplex ℝ (Fin (k + 1))) (x : (D.obj (c.obj 0)).X n) :
    (desc s).f n (mk c t x) = (s.app (c.obj 0)).f n x := rfl

variable (D)

/-- The inclusion of the term at `j`: `x ↦ (j, the vertex, x)`. -/
def inclusion (j : J) : D.obj j ⟶ spectrumHocolim D where
  f _ x := mk (D := D) (ComposableArrows.mk₀ j) (stdSimplex.vertex 0) x
  continuous_f _ := (Level.continuous_mk (ComposableArrows.mk₀ j)).comp
    (continuous_const.prodMk continuous_id)
  f_base _ := mk_base _ _
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl

variable {D}

theorem mk_zero {n : ℕ} (c : ComposableArrows J 0) (t : stdSimplex ℝ (Fin 1))
    (x : (D.obj (c.obj 0)).X n) : mk c t x = (inclusion D (c.obj 0)).f n x := by
  obtain ⟨j, rfl⟩ := ComposableArrows.mk₀_surjective c
  obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
  rfl

/-- The value at a vertex of the simplex of a chain. -/
theorem mk_vertex {n k : ℕ} (c : ComposableArrows J k) (i : Fin (k + 1))
    (x : (D.obj (c.obj 0)).X n) : mk c (stdSimplex.vertex i) x =
      (inclusion D (c.obj i)).f n ((D.map (c.map (homOfLE (Fin.zero_le i)))).f n x) := by
  have h := mk_simplex (D := D) (OrderHom.const (Fin (0 + 1)) i) c (stdSimplex.vertex 0) x
  rw [stdSimplex.map_vertex] at h
  exact h.trans (mk_zero (D := D) _ _ _)

theorem inclusion_map (α : J ⥤ K) (τ : D ⟶ α ⋙ E) (j : J) :
    inclusion D j ≫ map α τ = τ.app j ≫ inclusion E (α.obj j) := by
  have hf : (inclusion D j ≫ map α τ).f = (τ.app j ≫ inclusion E (α.obj j)).f :=
    funext fun n => funext fun x =>
      mk_zero (D := E) (ComposableArrows.mk₀ j ⋙ α) (stdSimplex.vertex 0) ((τ.app j).f n x)
  exact MatrixGroupSpectrum.Hom.mk.congr_simp _ _ hf _ _ _ _

theorem inclusion_desc {Y : OrthogonalSpectrum.{u}} (s : D ⟶ (Functor.const J).obj Y) (j : J) :
    inclusion D j ≫ desc s = s.app j := rfl

end spectrumHocolim

end ComplementaryLemmas
