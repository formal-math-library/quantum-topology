/-
The total complexes of sections of a compactified hypercovering.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Along
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Cochain
import Canon.FurtherNotions.DeligneWeights

/-!
# The total complexes of sections of a compactified hypercovering

The total complexes in the definition of Deligne's weights are complexes, and maps of coefficients
are maps of complexes.

## Main results

* `FurtherNotions.CompactifiedHypercovering.totalCoboundary_totalCoboundary`
* `FurtherNotions.CompactifiedHypercovering.coefficientCoboundary_coefficientCoboundary`
* `FurtherNotions.CompactifiedHypercovering.singularSectionsCoboundary_singularSectionsCoboundary`
-/

open AlgebraicTopology CategoryTheory Limits Opposite TopCat TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local instance] Module.Grassmannian.classicalTopology

namespace FurtherNotions

open Godement

/-- Sections are pulled back along a composite in two steps. -/
lemma onOpensMap_comp (F : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ) {R S T : TopCat.{0}} (f : R ⟶ S)
    (g : S ⟶ T) : onOpensMap F g ≫ (Presheaf.pushforward _ g).map (onOpensMap F f) =
      onOpensMap F (f ≫ g) := by
  ext V : 2
  exact congrArg ModuleCat.Hom.hom (F.map_comp _ _).symm

namespace CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-! ### The coboundary of a total complex of sections -/

section

variable {H} {G : ∀ p, ℕ → Coefficients (H.level p)} (d : ∀ p b, G p b ⟶ G p (b + 1))
  (f : ∀ p hp j b, G ⟨p, Nat.lt_of_succ_lt hp⟩ b ⟶
    (Presheaf.pushforward _ (H.levelFace p hp j)).obj (G ⟨p + 1, hp⟩ b)) (v : Sections G)

/-- The three parts of the coboundary of a total complex, with their signs. -/
lemma totalCoboundary_apply (p : Fin (r + 1)) (a b : ℕ) : totalCoboundary d f v p a b =
    innerCoboundary d v p a b + (-1 : ℚ) ^ b • outerCoboundary v p a b +
      (-1 : ℚ) ^ (a + b) • levelCoboundary f v p a b := rfl

/-- The alternating sum of the pull-backs along the faces, at a level `p + 1`. -/
lemma levelCoboundary_succ (p : ℕ) (hp : p + 1 < r + 1) (a b : ℕ) :
    levelCoboundary f v ⟨p + 1, hp⟩ a b = ∑ j : Fin (p + 2), (-1 : ℚ) ^ (j : ℕ) •
      (along _ (f p hp j b) (a + 1)).app (op ⊤) (v ⟨p, Nat.lt_of_succ_lt hp⟩ a b) :=
  LinearMap.sum_apply _ _ _

variable {d f}

/-- The differentials of the complexes `G_p` have the square zero on the total complex. -/
lemma innerCoboundary_innerCoboundary (hd : ∀ p b, d p b ≫ d p (b + 1) = 0) :
    innerCoboundary d (innerCoboundary d v) = 0 := by
  funext p a b
  match b with
  | 0 => rfl
  | 1 => exact map_zero (((power (a + 1)).map (d p 0)).app (op ⊤)).hom
  | b + 2 =>
    have h := (((power (a + 1)).map_comp (d p b) (d p (b + 1))).symm.trans
      (congrArg (power (a + 1)).map (hd p b))).trans ((power (a + 1)).map_zero _ _)
    exact congrArg (fun k => (k.app (op ⊤)).hom (v p a b)) h

/-- The differentials of the canonical resolutions have the square zero on the total complex. -/
lemma outerCoboundary_outerCoboundary : outerCoboundary (outerCoboundary v) = 0 := by
  funext p a b
  match a with
  | 0 => rfl
  | 1 => exact map_zero (((differential 1).app (G p b)).app (op ⊤)).hom
  | a + 2 =>
    exact congrArg (fun k => (k.app (op ⊤)).hom (v p a b)) (differential_comp (a + 1) (G p b))

/-- The differentials of the complexes commute with those of the canonical resolutions. -/
lemma innerCoboundary_outerCoboundary :
    innerCoboundary d (outerCoboundary v) = outerCoboundary (innerCoboundary d v) := by
  funext p a b
  match a, b with
  | 0, 0 => rfl
  | 0, b + 1 => exact map_zero (((power 1).map (d p b)).app (op ⊤)).hom
  | a + 1, 0 => exact (map_zero (((differential (a + 1)).app (G p 0)).app (op ⊤)).hom).symm
  | a + 1, b + 1 =>
    exact congrArg (fun k => (k.app (op ⊤)).hom (v p a b))
      ((differential (a + 1)).naturality (d p b)).symm

/-- The differentials of the canonical resolutions commute with the pull-backs along the faces. -/
lemma outerCoboundary_levelCoboundary :
    outerCoboundary (levelCoboundary f v) = levelCoboundary f (outerCoboundary v) := by
  funext ⟨p, hp⟩ a b
  match p, a with
  | 0, 0 => rfl
  | 0, a + 1 => exact map_zero (((differential (a + 1)).app (G ⟨0, hp⟩ b)).app (op ⊤)).hom
  | p + 1, 0 =>
    rw [levelCoboundary_succ]
    exact (Finset.sum_eq_zero fun j _ => (congrArg _ (map_zero _)).trans (smul_zero _)).symm
  | p + 1, a + 1 =>
    rw [levelCoboundary_succ]
    refine (congrArg (((differential (a + 1)).app (G ⟨p + 1, hp⟩ b)).app (op ⊤)).hom
      (levelCoboundary_succ f v p hp a b)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg _ ?_)
    exact congrArg (fun k => (k.app (op ⊤)).hom (v _ a b))
      (differential_along _ (f p hp j b) (a + 1)).symm

/-- The differentials of the complexes commute with the pull-backs along the faces. -/
lemma innerCoboundary_levelCoboundary (hf : ∀ p hp j b, f p hp j b ≫
      (Presheaf.pushforward _ (H.levelFace p hp j)).map (d ⟨p + 1, hp⟩ b) =
        d ⟨p, Nat.lt_of_succ_lt hp⟩ b ≫ f p hp j (b + 1)) :
    innerCoboundary d (levelCoboundary f v) = levelCoboundary f (innerCoboundary d v) := by
  funext ⟨p, hp⟩ a b
  match p, b with
  | 0, 0 => rfl
  | 0, b + 1 => exact map_zero (((power (a + 1)).map (d ⟨0, hp⟩ b)).app (op ⊤)).hom
  | p + 1, 0 =>
    rw [levelCoboundary_succ]
    exact (Finset.sum_eq_zero fun j _ => (congrArg _ (map_zero _)).trans (smul_zero _)).symm
  | p + 1, b + 1 =>
    rw [levelCoboundary_succ]
    refine (congrArg (((power (a + 1)).map (d ⟨p + 1, hp⟩ b)).app (op ⊤)).hom
      (levelCoboundary_succ f v p hp a b)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg _ ?_)
    exact congrArg (fun k => (k.app (op ⊤)).hom (v _ a b))
      ((along_map _ (f p hp j b) (d _ b) (a + 1)).trans
        ((congrArg (along _ · (a + 1)) (hf p hp j b)).trans (map_along _ _ _ _).symm))

/-- The differentials of the complexes, applied to a coboundary of the total complex. -/
lemma innerCoboundary_total (p : Fin (r + 1)) (a b : ℕ) :
    innerCoboundary d (totalCoboundary d f v) p a b =
      innerCoboundary d (innerCoboundary d v) p a b -
        (-1 : ℚ) ^ b • innerCoboundary d (outerCoboundary v) p a b -
          (-1 : ℚ) ^ (a + b) • innerCoboundary d (levelCoboundary f v) p a b := by
  match b with
  | 0 => exact (by simp : (0 : ((power (a + 1)).obj (G p 0)).obj (op ⊤)) =
      0 - (-1 : ℚ) ^ 0 • 0 - (-1 : ℚ) ^ (a + 0) • 0)
  | b + 1 =>
    have h (x y z : ((power (a + 1)).obj (G p b)).obj (op ⊤)) (s t : ℚ)
        (k : ((power (a + 1)).obj (G p b)).obj (op ⊤) →ₗ[ℚ]
          ((power (a + 1)).obj (G p (b + 1))).obj (op ⊤)) :
        k (x + s • y + t • z) = k x - (s * -1) • k y - (t * -1) • k z := by
      rw [map_add, map_add, map_smul, map_smul]
      module
    rw [← add_assoc, pow_succ, pow_succ]
    exact h _ _ _ _ _ (((power (a + 1)).map (d p b)).app (op ⊤)).hom

/-- The differentials of the canonical resolutions, applied to a coboundary of the total complex. -/
lemma outerCoboundary_total (p : Fin (r + 1)) (a b : ℕ) :
    outerCoboundary (totalCoboundary d f v) p a b = outerCoboundary (innerCoboundary d v) p a b +
      (-1 : ℚ) ^ b • outerCoboundary (outerCoboundary v) p a b -
        (-1 : ℚ) ^ (a + b) • outerCoboundary (levelCoboundary f v) p a b := by
  match a with
  | 0 => exact (by simp : (0 : ((power 1).obj (G p b)).obj (op ⊤)) =
      0 + (-1 : ℚ) ^ b • 0 - (-1 : ℚ) ^ (0 + b) • 0)
  | a + 1 =>
    have h (x y z : ((power (a + 1)).obj (G p b)).obj (op ⊤)) (s t : ℚ)
        (k : ((power (a + 1)).obj (G p b)).obj (op ⊤) →ₗ[ℚ]
          ((power (a + 2)).obj (G p b)).obj (op ⊤)) :
        k (x + s • y + t • z) = k x + s • k y - (t * -1) • k z := by
      rw [map_add, map_add, map_smul, map_smul]
      module
    have e : (-1 : ℚ) ^ (a + 1 + b) = (-1) ^ (a + b) * -1 := by rw [add_right_comm, pow_succ]
    rw [e]
    exact h _ _ _ _ _ (((differential (a + 1)).app (G p b)).app (op ⊤)).hom

/-- The pull-backs along the faces, applied to a coboundary of the total complex. -/
lemma levelCoboundary_total (p : Fin (r + 1)) (a b : ℕ) :
    levelCoboundary f (totalCoboundary d f v) p a b =
      levelCoboundary f (innerCoboundary d v) p a b +
        (-1 : ℚ) ^ b • levelCoboundary f (outerCoboundary v) p a b +
          (-1 : ℚ) ^ (a + b) • levelCoboundary f (levelCoboundary f v) p a b := by
  obtain ⟨p, hp⟩ := p
  match p with
  | 0 => exact (by simp : (0 : ((power (a + 1)).obj (G ⟨0, hp⟩ b)).obj (op ⊤)) =
      0 + (-1 : ℚ) ^ b • 0 + (-1 : ℚ) ^ (a + b) • 0)
  | p + 1 =>
    simp only [levelCoboundary_succ, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [totalCoboundary_apply, map_add, map_add, map_smul, map_smul]
    module

/-- The total complex is a complex. -/
theorem totalCoboundary_totalCoboundary (hd : ∀ p b, d p b ≫ d p (b + 1) = 0)
    (hf : ∀ p hp j b, f p hp j b ≫
      (Presheaf.pushforward _ (H.levelFace p hp j)).map (d ⟨p + 1, hp⟩ b) =
        d ⟨p, Nat.lt_of_succ_lt hp⟩ b ≫ f p hp j (b + 1))
    (hl : levelCoboundary f (levelCoboundary f v) = 0) :
    totalCoboundary d f (totalCoboundary d f v) = 0 := by
  funext p a b
  rw [totalCoboundary_apply, innerCoboundary_total, outerCoboundary_total, levelCoboundary_total,
    innerCoboundary_innerCoboundary v hd, outerCoboundary_outerCoboundary, hl,
    innerCoboundary_outerCoboundary, outerCoboundary_levelCoboundary,
    innerCoboundary_levelCoboundary v hf]
  simp only [Pi.zero_apply]
  module

/-- The alternating sum of the pull-backs along the faces has the square zero when these are part of
pull-backs along all maps of levels over `M`. -/
lemma levelCoboundary_levelCoboundary
    (φ : ∀ {p q} (g : H.level q ⟶ H.level p), (∀ x, H.toBase p (g x) = H.toBase q x) → ∀ b,
      G p b ⟶ (Presheaf.pushforward _ g).obj (G q b))
    (hφ : ∀ {l p q} (g : H.level q ⟶ H.level p) hg (g' : H.level l ⟶ H.level q) hg' b,
      φ g hg b ≫ (Presheaf.pushforward _ g).map (φ g' hg' b) =
        φ (g' ≫ g) (fun x => (hg (g' x)).trans (hg' x)) b) :
    levelCoboundary (fun p hp j b => φ (H.levelFace p hp j) (H.toBase_face p hp j) b)
      (levelCoboundary (fun p hp j b => φ (H.levelFace p hp j) (H.toBase_face p hp j) b) v) =
        0 := by
  funext ⟨p, hp⟩ a b
  match p with
  | 0 => rfl
  | 1 =>
    rw [levelCoboundary_succ]
    exact Finset.sum_eq_zero fun j _ => (congrArg _ (map_zero _)).trans (smul_zero _)
  | p + 2 =>
    rw [levelCoboundary_succ]
    simp only [levelCoboundary_succ, map_sum, map_smul]
    refine sum_smul_sum_smul_eq_zero (A := ((power (a + 1)).obj (G ⟨p + 2, hp⟩ b)).obj (op ⊤))
      (fun i j => (along _ (φ (H.levelFace (p + 1) hp i) (H.toBase_face (p + 1) hp i) b)
        (a + 1)).app (op ⊤) ((along _ (φ (H.levelFace p (Nat.lt_of_succ_lt hp) j)
          (H.toBase_face p (Nat.lt_of_succ_lt hp) j) b) (a + 1)).app (op ⊤) (v _ a b)))
      fun i j hij => ?_
    have h : H.levelFace (p + 1) hp j.succ ≫ H.levelFace p (Nat.lt_of_succ_lt hp) i =
        H.levelFace (p + 1) hp i.castSucc ≫ H.levelFace p (Nat.lt_of_succ_lt hp) j :=
      TopCat.hom_ext (ContinuousMap.ext (H.levels.face_face p hp i j hij))
    have eq_of_eq {p q : Fin (r + 1)} {g g' : H.level q ⟶ H.level p} (h : g = g') hg hg'
        (w : ((power (a + 1)).obj (G p b)).obj (op ⊤)) :
        ((along _ (φ g hg b) (a + 1)).app (op ⊤) w : ((power (a + 1)).obj (G q b)).obj (op ⊤)) =
          (along _ (φ g' hg' b) (a + 1)).app (op ⊤) w := by
      subst h
      rfl
    have key {l p q : Fin (r + 1)} (g : H.level q ⟶ H.level p) hg (g' : H.level l ⟶ H.level q) hg'
        (w : ((power (a + 1)).obj (G p b)).obj (op ⊤)) :
        (along _ (φ g' hg' b) (a + 1)).app (op ⊤) ((along _ (φ g hg b) (a + 1)).app (op ⊤) w) =
          (along _ (φ (g' ≫ g) (fun x => (hg (g' x)).trans (hg' x)) b) (a + 1)).app (op ⊤) w :=
      congrArg (fun k => (k.app (op ⊤)).hom w) ((along_comp g' g (φ g hg b) (φ g' hg' b)
        (a + 1)).trans (congrArg (along _ · (a + 1)) (hφ g hg g' hg' b)))
    refine (key (H.levelFace p (Nat.lt_of_succ_lt hp) i) (H.toBase_face p (Nat.lt_of_succ_lt hp) i)
      (H.levelFace (p + 1) hp j.succ) (H.toBase_face (p + 1) hp j.succ) _).trans (Eq.trans ?_
        (key (H.levelFace p (Nat.lt_of_succ_lt hp) j) (H.toBase_face p (Nat.lt_of_succ_lt hp) j)
          (H.levelFace (p + 1) hp i.castSucc) (H.toBase_face (p + 1) hp i.castSucc) _).symm)
    exact eq_of_eq h _ _ _

/-- Maps of presheaves that commute with the differentials and with the pull-backs along the faces
give a map of the total complexes. -/
theorem sectionMap_totalCoboundary {G' : ∀ p, ℕ → Coefficients (H.level p)}
    {d' : ∀ p b, G' p b ⟶ G' p (b + 1)} {f' : ∀ p hp j b, G' ⟨p, Nat.lt_of_succ_lt hp⟩ b ⟶
      (Presheaf.pushforward _ (H.levelFace p hp j)).obj (G' ⟨p + 1, hp⟩ b)}
    (φ : ∀ p b, G p b ⟶ G' p b) (hd : ∀ p b, d p b ≫ φ p (b + 1) = φ p b ≫ d' p b)
    (hf : ∀ p hp j b, f p hp j b ≫
      (Presheaf.pushforward _ (H.levelFace p hp j)).map (φ ⟨p + 1, hp⟩ b) =
        φ ⟨p, Nat.lt_of_succ_lt hp⟩ b ≫ f' p hp j b) :
    sectionMap φ (totalCoboundary d f v) = totalCoboundary d' f' (sectionMap φ v) := by
  have h1 (p : Fin (r + 1)) (a b : ℕ) : ((power (a + 1)).map (φ p b)).app (op ⊤)
      (innerCoboundary d v p a b) = innerCoboundary d' (sectionMap φ v) p a b := by
    match b with
    | 0 => exact map_zero (((power (a + 1)).map (φ p 0)).app (op ⊤)).hom
    | b + 1 =>
      exact congrArg (fun k => (k.app (op ⊤)).hom (v p a b))
        (((power (a + 1)).map_comp _ _).symm.trans
          ((congrArg (power (a + 1)).map (hd p b)).trans ((power (a + 1)).map_comp _ _)))
  have h2 (p : Fin (r + 1)) (a b : ℕ) : ((power (a + 1)).map (φ p b)).app (op ⊤)
      (outerCoboundary v p a b) = outerCoboundary (sectionMap φ v) p a b := by
    match a with
    | 0 => exact map_zero (((power 1).map (φ p b)).app (op ⊤)).hom
    | a + 1 =>
      exact congrArg (fun k => (k.app (op ⊤)).hom (v p a b))
        ((differential (a + 1)).naturality (φ p b)).symm
  have h3 (p : Fin (r + 1)) (a b : ℕ) : ((power (a + 1)).map (φ p b)).app (op ⊤)
      (levelCoboundary f v p a b) = levelCoboundary f' (sectionMap φ v) p a b := by
    obtain ⟨p, hp⟩ := p
    match p with
    | 0 => exact map_zero (((power (a + 1)).map (φ ⟨0, hp⟩ b)).app (op ⊤)).hom
    | p + 1 =>
      rw [levelCoboundary_succ, levelCoboundary_succ, map_sum]
      refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg _ ?_)
      exact congrArg (fun k => (k.app (op ⊤)).hom (v _ a b)) ((along_map _ (f p hp j b) (φ _ b)
        (a + 1)).trans
          ((congrArg (along _ · (a + 1)) (hf p hp j b)).trans (map_along _ _ _ _).symm))
  have h4 {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W] (k : V →ₗ[ℚ] W)
      (s t : ℚ) (x y z : V) : k (x + s • y + t • z) = k x + s • k y + t • k z := by simp
  funext p a b
  refine (h4 (((power (a + 1)).map (φ p b)).app (op ⊤)).hom _ _ _ _ _).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h1 p a b) (congrArg _ (h2 p a b)))
    (congrArg _ (h3 p a b))

end

/-! ### The complexes `R j_p_* F` -/

variable (F : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ)

/-- A map of levels over `M` gives a map of their open parts. -/
def openMap {p q : Fin (r + 1)} (g : H.level q ⟶ H.level p)
    (hg : ∀ x, H.toBase p (g x) = H.toBase q x) :
    TopCat.of (H.openPart q) ⟶ TopCat.of (H.openPart p) :=
  TopCat.ofHom ⟨Subtype.map (Prod.map g id) fun y hy => (hg y.1).trans hy,
    (g.hom.continuous.prodMap continuous_id).subtype_map _⟩

/-- The pull-back of `R j_p_* F` along a map of levels over `M`. -/
def directImageAlong {p q : Fin (r + 1)} (g : H.level q ⟶ H.level p)
    (hg : ∀ x, H.toBase p (g x) = H.toBase q x) (b : ℕ) :
    H.directImage F p b ⟶ (Presheaf.pushforward _ g).obj (H.directImage F q b) :=
  (Presheaf.pushforward _ (H.inclusion p)).map
    (along _ (onOpensMap F (H.openMap g hg)) (b + 1))

/-- The complexes `R j_p_* F` are pulled back along a composite of maps of levels in two steps. -/
lemma directImageAlong_comp {l p q : Fin (r + 1)} (g : H.level q ⟶ H.level p)
    (hg : ∀ x, H.toBase p (g x) = H.toBase q x) (g' : H.level l ⟶ H.level q)
    (hg' : ∀ x, H.toBase q (g' x) = H.toBase l x) (b : ℕ) :
    H.directImageAlong F g hg b ≫ (Presheaf.pushforward _ g).map (H.directImageAlong F g' hg' b) =
      H.directImageAlong F (g' ≫ g) (fun x => (hg (g' x)).trans (hg' x)) b :=
  ((Presheaf.pushforward _ (H.inclusion p)).map_comp _ _).symm.trans
    (congrArg (Presheaf.pushforward _ (H.inclusion p)).map
      ((along_comp (H.openMap g' hg') (H.openMap g hg) (onOpensMap F (H.openMap g hg))
        (onOpensMap F (H.openMap g' hg')) (b + 1)).trans
          (congrArg (along _ · (b + 1)) (onOpensMap_comp F _ _))))

/-- The direct images `R j_p_* F` are complexes. -/
lemma directImageDifferential_comp (p : Fin (r + 1)) (b : ℕ) :
    H.directImageDifferential F p b ≫ H.directImageDifferential F p (b + 1) = 0 :=
  ((Presheaf.pushforward _ (H.inclusion p)).map_comp _ _).symm.trans
    ((congrArg (Presheaf.pushforward _ (H.inclusion p)).map (differential_comp (b + 1) _)).trans
      ((Presheaf.pushforward _ (H.inclusion p)).map_zero _ _))

/-- The pull-backs along the faces are maps of the complexes `R j_p_* F`. -/
lemma directImageFace_differential (p : ℕ) (hp : p + 1 < r + 1) (j : Fin (p + 2)) (b : ℕ) :
    H.directImageFace F p hp j b ≫ (Presheaf.pushforward _ (H.levelFace p hp j)).map
        (H.directImageDifferential F ⟨p + 1, hp⟩ b) =
      H.directImageDifferential F ⟨p, Nat.lt_of_succ_lt hp⟩ b ≫
        H.directImageFace F p hp j (b + 1) :=
  ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _).symm.trans
    ((congrArg (Presheaf.pushforward _ (H.inclusion _)).map (differential_along _
      (onOpensMap F (TopCat.ofHom (H.openPartFace p hp j))) (b + 1)).symm).trans
        ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _))

/-- The total complex of the complexes `RΓ(X_p, R j_p_* F)` is a complex. -/
theorem coefficientCoboundary_coefficientCoboundary (v : Sections (H.directImage F)) :
    H.coefficientCoboundary F (H.coefficientCoboundary F v) = 0 :=
  totalCoboundary_totalCoboundary v (H.directImageDifferential_comp F)
    (H.directImageFace_differential F)
    (levelCoboundary_levelCoboundary v (H.directImageAlong F) (H.directImageAlong_comp F))

variable {F} {F' F'' : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ}

/-- A map of coefficients is a map of complexes. -/
theorem coefficientMap_coefficientCoboundary (φ : F ⟶ F') (v : Sections (H.directImage F)) :
    H.coefficientMap φ (H.coefficientCoboundary F v) =
      H.coefficientCoboundary F' (H.coefficientMap φ v) := by
  refine sectionMap_totalCoboundary v _ (fun p b => ?_) fun p hp j b => ?_
  · exact ((Presheaf.pushforward _ (H.inclusion p)).map_comp _ _).symm.trans
      ((congrArg (Presheaf.pushforward _ (H.inclusion p)).map
        ((differential (b + 1)).naturality
          (Functor.whiskerLeft (Opens.toTopCat _).op φ)).symm).trans
          ((Presheaf.pushforward _ (H.inclusion p)).map_comp _ _))
  · have h : onOpensMap F (TopCat.ofHom (H.openPartFace p hp j)) ≫
        (Presheaf.pushforward _ (TopCat.ofHom (H.openPartFace p hp j))).map
          (Functor.whiskerLeft (Opens.toTopCat _).op φ) =
        Functor.whiskerLeft (Opens.toTopCat _).op φ ≫
          onOpensMap F' (TopCat.ofHom (H.openPartFace p hp j)) := by
      ext V : 2
      exact congrArg ModuleCat.Hom.hom (φ.naturality _)
    exact ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _).symm.trans
      ((congrArg (Presheaf.pushforward _ (H.inclusion _)).map
        ((along_map _ (onOpensMap F (TopCat.ofHom (H.openPartFace p hp j))) _ (b + 1)).trans
          ((congrArg (along _ · (b + 1)) h).trans (map_along _ _ _ _).symm))).trans
            ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _))

/-- The map of total complexes of a composite of maps of coefficients is the composite. -/
lemma coefficientMap_coefficientMap (φ : F ⟶ F') (ψ : F' ⟶ F'') (v : Sections (H.directImage F)) :
    H.coefficientMap ψ (H.coefficientMap φ v) = H.coefficientMap (φ ≫ ψ) v := by
  funext p a b
  have h := ((power (a + 1)).map_comp _ _).symm.trans (congrArg (power (a + 1)).map
    (((Presheaf.pushforward _ (H.inclusion p)).map_comp _ _).symm.trans
      (congrArg (Presheaf.pushforward _ (H.inclusion p)).map ((power (b + 1)).map_comp
        (Functor.whiskerLeft (Opens.toTopCat _).op φ)
        (Functor.whiskerLeft (Opens.toTopCat _).op ψ)).symm)))
  exact congrArg (fun k => (k.app (op ⊤)).hom (v p a b)) h

/-- The zero map of coefficients gives the zero map of total complexes. -/
lemma coefficientMap_zero (v : Sections (H.directImage F)) :
    H.coefficientMap (0 : F ⟶ F') v = 0 := by
  funext p a b
  have h := (congrArg (power (a + 1)).map ((congrArg (Presheaf.pushforward _ (H.inclusion p)).map
    ((power (b + 1)).map_zero (onOpens F _) (onOpens F' _))).trans
      ((Presheaf.pushforward _ (H.inclusion p)).map_zero _ _))).trans ((power (a + 1)).map_zero _ _)
  exact congrArg (fun k => (k.app (op ⊤)).hom (v p a b)) h

/-! ### The total complex of the singular cochains -/

/-- The coboundary of the singular cochains has the square zero. -/
lemma singularDifferential_comp (q : ℕ) :
    singularDifferential q ≫ singularDifferential (q + 1) = 0 :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun a =>
    singularCoboundary_sq_apply ℚ _ ℚ q a))

/-- Constants are cocycles. -/
lemma constants_comp : constants ≫ singularDifferential 0 = 0 :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun (c : ℚ) => funext fun _ =>
    (by simp [Fin.sum_univ_two] : ∑ i : Fin 2, ((-1) ^ (i : ℕ) : ℤ) • c = 0)))

/-- The total complex of the singular cochains is a complex. -/
theorem singularSectionsCoboundary_singularSectionsCoboundary (v : H.SingularSections) :
    H.singularSectionsCoboundary (H.singularSectionsCoboundary v) = 0 := by
  have h0 : H.singularSectionsCoboundary v 0 = H.coefficientCoboundary _ (v 0) := rfl
  have h (w : H.SingularSections) (q : ℕ) : H.singularSectionsCoboundary w (q + 1) =
      H.coefficientMap (singularDifferential q) (w q) +
        (-1 : ℚ) ^ (q + 1) • H.coefficientCoboundary _ (w (q + 1)) := rfl
  funext q
  match q with
  | 0 => exact H.coefficientCoboundary_coefficientCoboundary _ _
  | 1 =>
    rw [h, h, h0, map_add, map_smul, H.coefficientCoboundary_coefficientCoboundary,
      coefficientMap_coefficientCoboundary]
    simp
  | q + 2 =>
    rw [h, h, h, map_add, map_smul, map_add, map_smul, coefficientMap_coefficientMap,
      singularDifferential_comp, coefficientMap_zero, H.coefficientCoboundary_coefficientCoboundary,
      coefficientMap_coefficientCoboundary, pow_succ _ (q + 1)]
    simp only [Pi.zero_apply]
    module

end CompactifiedHypercovering

end FurtherNotions
