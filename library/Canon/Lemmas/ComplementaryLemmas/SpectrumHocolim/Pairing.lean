import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Homotopy

/-!
# Products of homotopy colimits

Natural based maps `C(j)ₙ × E(k)ₘ → D(B(j, k))ₚ` induce a map from the product of levels of the
homotopy colimits of `C` and `E` to a level of the homotopy colimit of `D`. It is continuous on the
product with every locally compact space over a piece of the second factor.
-/

open CategoryTheory

universe u

namespace ComplementaryLemmas

namespace spectrumHocolim

variable {J K L : Type u} [SmallCategory J] [SmallCategory K] [SmallCategory L]

/-- Natural maps `C(j)ₙ × E(k)ₘ → D(B(j, k))ₚ` that send base points to base points. -/
structure LevelPairing (B : J × K ⥤ L) (C : J ⥤ OrthogonalSpectrum.{u})
    (E : K ⥤ OrthogonalSpectrum.{u}) (D : L ⥤ OrthogonalSpectrum.{u}) (n m p : ℕ) where
  /-- The maps. -/
  toFun (j : J) (k : K) : (C.obj j).X n → (E.obj k).X m → (D.obj (B.obj (j, k))).X p
  naturality {j j' : J} {k k' : K} (f : j ⟶ j') (g : k ⟶ k') (x : (C.obj j).X n)
    (y : (E.obj k).X m) : toFun j' k' ((C.map f).f n x) ((E.map g).f m y) =
      (D.map (B.map (X := (j, k)) (Y := (j', k')) (f, g))).f p (toFun j k x y)
  base_left (j : J) (k : K) (y : (E.obj k).X m) :
    toFun j k ((C.obj j).base n) y = (D.obj (B.obj (j, k))).base p
  base_right (j : J) (k : K) (x : (C.obj j).X n) :
    toFun j k x ((E.obj k).base m) = (D.obj (B.obj (j, k))).base p

variable {B : J × K ⥤ L} {C : J ⥤ OrthogonalSpectrum.{u}} {E : K ⥤ OrthogonalSpectrum.{u}}
  {D : L ⥤ OrthogonalSpectrum.{u}} {n m p : ℕ} (β : LevelPairing B C E D n m p)

theorem LevelPairing.naturality_left {j j' : J} (k : K) (f : j ⟶ j') (x : (C.obj j).X n)
    (y : (E.obj k).X m) : β.toFun j' k ((C.map f).f n x) y =
      (D.map (B.map (X := (j, k)) (Y := (j', k)) (f, 𝟙 k))).f p (β.toFun j k x y) := by
  have h := β.naturality f (𝟙 k) x y
  rw [E.map_id] at h
  exact h

theorem LevelPairing.naturality_right (j : J) {k k' : K} (g : k ⟶ k') (x : (C.obj j).X n)
    (y : (E.obj k).X m) : β.toFun j k' x ((E.map g).f m y) =
      (D.map (B.map (X := (j, k)) (Y := (j, k')) (𝟙 j, g))).f p (β.toFun j k x y) := by
  have h := β.naturality (𝟙 j) g x y
  rw [C.map_id] at h
  exact h

/-- The induced map of homotopy colimits. -/
noncomputable def pairing : (spectrumHocolim C).X n → (spectrumHocolim E).X m →
    (spectrumHocolim D).X p :=
  Level.lift (fun _ c s x => Level.lift
      (fun _ c' t y => gridPoint (D := D) B c c' s t (β.toFun (c.obj 0) (c'.obj 0) x y))
      ((spectrumHocolim D).base p)
      (fun _ _ θ c' t y => (gridPoint_map_right (D := D) B θ c c' s t _).trans
        (congrArg (gridPoint (D := D) B c (θ.monotone.functor ⋙ c') s t)
          (β.naturality_right _ _ x y).symm))
      fun _ c' t => (congrArg (gridPoint (D := D) B c c' s t) (β.base_right _ _ x)).trans
        (gridPoint_base _ _ _ _ _))
    (fun _ => (spectrumHocolim D).base p)
    (fun _ _ θ c s x => funext fun z => by
      induction z using Level.ind with
      | h₀ => rfl
      | h _ c' t y =>
        exact (gridPoint_map_left (D := D) B θ c c' s t _).trans
          (congrArg (gridPoint (D := D) B (θ.monotone.functor ⋙ c) c' s t)
            (β.naturality_left _ _ x y).symm))
    fun _ c s => funext fun z => by
      induction z using Level.ind with
      | h₀ => rfl
      | h _ c' t y =>
        exact (congrArg (gridPoint (D := D) B c c' s t) (β.base_left _ _ y)).trans
          (gridPoint_base _ _ _ _ _)

theorem pairing_mk {k l : ℕ} (c : ComposableArrows J k) (c' : ComposableArrows K l)
    (s : stdSimplex ℝ (Fin (k + 1))) (t : stdSimplex ℝ (Fin (l + 1))) (x : (C.obj (c.obj 0)).X n)
    (y : (E.obj (c'.obj 0)).X m) : pairing β (mk c s x) (mk c' t y) =
      gridPoint (D := D) B c c' s t (β.toFun (c.obj 0) (c'.obj 0) x y) := rfl

/-- On terms the pairing is the given map. -/
theorem pairing_inclusion (j : J) (k : K) (x : (C.obj j).X n) (y : (E.obj k).X m) :
    pairing β ((inclusion C j).f n x) ((inclusion E k).f m y) =
      (inclusion D (B.obj (j, k))).f p (β.toFun j k x y) :=
  (gridPoint_zero_right (D := D) B (ComposableArrows.mk₀ j) (ComposableArrows.mk₀ k) _ _ _).trans
    (mk_zero (D := D) _ _ _)

theorem pairing_base_left (w : (spectrumHocolim E).X m) :
    pairing β ((spectrumHocolim C).base n) w = (spectrumHocolim D).base p := rfl

theorem pairing_base_right (z : (spectrumHocolim C).X n) :
    pairing β z ((spectrumHocolim E).base m) = (spectrumHocolim D).base p := by
  induction z using ind with
  | h₀ => rfl
  | h _ c s x => rfl

/-- The pairing is continuous on the product with every locally compact space over a piece of the
second factor. -/
theorem continuous_pairing {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] {l : ℕ}
    (c' : ComposableArrows K l) (hβ : ∀ j, Continuous fun q : (C.obj j).X n ×
      (E.obj (c'.obj 0)).X m => β.toFun j (c'.obj 0) q.1 q.2)
    {t : Y → stdSimplex ℝ (Fin (l + 1))} (ht : Continuous t) {y : Y → (E.obj (c'.obj 0)).X m}
    (hy : Continuous y) : Continuous fun q : (spectrumHocolim C).X n × Y =>
      pairing β q.1 (mk c' (t q.2) (y q.2)) :=
  continuous_prod continuous_const fun k c =>
    (continuous_gridPoint (D := D) (n := p) B c c').comp
      (f := fun q : (stdSimplex ℝ (Fin (k + 1)) × (C.obj (c.obj 0)).X n) × Y =>
        ((q.1.1, t q.2), β.toFun (c.obj 0) (c'.obj 0) q.1.2 (y q.2)))
      (((continuous_fst.comp continuous_fst).prodMk (ht.comp continuous_snd)).prodMk
        ((hβ (c.obj 0)).comp ((continuous_snd.comp continuous_fst).prodMk
          (hy.comp continuous_snd))))

/-- The pairing is compatible with the orthogonal groups if the given maps are. -/
theorem pairing_act (A : Matrix.orthogonalGroup (Fin n) ℝ) (A' : Matrix.orthogonalGroup (Fin m) ℝ)
    (A'' : Matrix.orthogonalGroup (Fin p) ℝ) (h : ∀ j k x y, β.toFun j k ((C.obj j).act n A x)
      ((E.obj k).act m A' y) = (D.obj (B.obj (j, k))).act p A'' (β.toFun j k x y))
    (z : (spectrumHocolim C).X n) (w : (spectrumHocolim E).X m) :
    pairing β ((spectrumHocolim C).act n A z) ((spectrumHocolim E).act m A' w) =
      (spectrumHocolim D).act p A'' (pairing β z w) := by
  induction z using ind with
  | h₀ => exact ((spectrumHocolim D).act_base p A'').symm
  | h _ c s x =>
    induction w using ind with
    | h₀ => exact ((spectrumHocolim D).act_base p A'').symm
    | h _ c' t y =>
      rw [act_mk, act_mk, pairing_mk, pairing_mk, h]
      exact act_gridPoint (D := D) B A'' c c' s t _

/-- The pairing is compatible with the structure maps of the second factor if the given maps
are. -/
theorem pairing_σ {m' p' q : ℕ} (β' : LevelPairing B C E D n m' p') (hm : m + q = m')
    (hp : p + q = p') (v : OnePoint (Fin q → ℝ)) (h : ∀ j k x y, β'.toFun j k x
      ((E.obj k).σ m q m' hm y v) = (D.obj (B.obj (j, k))).σ p q p' hp (β.toFun j k x y) v)
    (z : (spectrumHocolim C).X n) (w : (spectrumHocolim E).X m) :
    pairing β' z ((spectrumHocolim E).σ m q m' hm w v) =
      (spectrumHocolim D).σ p q p' hp (pairing β z w) v := by
  induction z using ind with
  | h₀ => exact ((spectrumHocolim D).σ_base p q p' hp v).symm
  | h _ c s x =>
    induction w using ind with
    | h₀ => exact ((spectrumHocolim D).σ_base p q p' hp v).symm
    | h _ c' t y =>
      rw [σ_mk, pairing_mk, pairing_mk, h]
      exact σ_gridPoint (D := D) B hp v c c' s t _

/-- The pairing is compatible with the structure maps of the first factor, up to the action of an
orthogonal matrix, if the given maps are. -/
theorem pairing_σ_left {n' p' q : ℕ} (β' : LevelPairing B C E D n' m p') (hn : n + q = n')
    (hp : p + q = p') (A : Matrix.orthogonalGroup (Fin p') ℝ) (v : OnePoint (Fin q → ℝ))
    (h : ∀ j k x y, β'.toFun j k ((C.obj j).σ n q n' hn x v) y = (D.obj (B.obj (j, k))).act p' A
      ((D.obj (B.obj (j, k))).σ p q p' hp (β.toFun j k x y) v))
    (z : (spectrumHocolim C).X n) (w : (spectrumHocolim E).X m) :
    pairing β' ((spectrumHocolim C).σ n q n' hn z v) w =
      (spectrumHocolim D).act p' A ((spectrumHocolim D).σ p q p' hp (pairing β z w) v) := by
  have h₀ : (spectrumHocolim D).act p' A ((spectrumHocolim D).σ p q p' hp
      ((spectrumHocolim D).base p) v) = (spectrumHocolim D).base p' := by
    rw [(spectrumHocolim D).σ_base, (spectrumHocolim D).act_base]
  induction z using ind with
  | h₀ => exact h₀.symm
  | h _ c s x =>
    induction w using ind with
    | h₀ => exact h₀.symm
    | h _ c' t y =>
      rw [σ_mk, pairing_mk, pairing_mk, h]
      exact (act_gridPoint (D := D) B A c c' s t _).trans
        (congrArg ((spectrumHocolim D).act p' A) (σ_gridPoint (D := D) B hp v c c' s t _))

section Natural

variable {C' : J ⥤ OrthogonalSpectrum.{u}} {E' : K ⥤ OrthogonalSpectrum.{u}}
  {D' : L ⥤ OrthogonalSpectrum.{u}}

theorem map_gridPoint (δ : D ⟶ 𝟭 L ⋙ D') {k l : ℕ} (c : ComposableArrows J k)
    (c' : ComposableArrows K l) (s : stdSimplex ℝ (Fin (k + 1))) (t : stdSimplex ℝ (Fin (l + 1)))
    (x : (D.obj (B.obj (c.obj 0, c'.obj 0))).X p) : (map (𝟭 L) δ).f p (gridPoint B c c' s t x) =
      gridPoint (D := D') B c c' s t ((δ.app _).f p x) :=
  congrArg (mk (D := D') _ _)
    (congrFun (congrFun (congrArg MatrixGroupSpectrum.Hom.f (δ.naturality _)) p) x)

/-- Maps of diagrams that take the given maps to given maps take the pairing to the pairing. -/
theorem pairing_map (β' : LevelPairing B C' E' D' n m p) (γ : C ⟶ 𝟭 J ⋙ C') (ε : E ⟶ 𝟭 K ⋙ E')
    (δ : D ⟶ 𝟭 L ⋙ D') (h : ∀ j k x y, (δ.app (B.obj (j, k))).f p (β.toFun j k x y) =
      β'.toFun j k ((γ.app j).f n x) ((ε.app k).f m y))
    (z : (spectrumHocolim C).X n) (w : (spectrumHocolim E).X m) :
    (map (𝟭 L) δ).f p (pairing β z w) =
      pairing β' ((map (𝟭 J) γ).f n z) ((map (𝟭 K) ε).f m w) := by
  induction z using ind with
  | h₀ => rfl
  | h _ c s x =>
    induction w using ind with
    | h₀ => rfl
    | h _ c' t y =>
      rw [pairing_mk, map_gridPoint, h]
      rfl

end Natural

end spectrumHocolim

end ComplementaryLemmas
