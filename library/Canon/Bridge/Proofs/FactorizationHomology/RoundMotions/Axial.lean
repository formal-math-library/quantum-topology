/-
Embeddings of planes that keep the real axis, and the homotopies between their tame paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.TrivialLoops

/-!
# Axial embeddings of planes

An embedding of planes is axial when it maps the real axes increasingly into real axes and keeps
the order of the planes. At the origins of such an embedding the centres are in order on the axis
and the complex linear parts of the derivatives have positive real part, a convex condition; so a
tame loop of axial embeddings is contractible.

## Main definitions

* `FactorizationHomology.Bridge.IsAxial`

## Main results

* `FactorizationHomology.Bridge.pathClass_eq_of_axial`
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n : ℕ}

/-- An embedding of planes that maps real axes increasingly into real axes, in order. -/
structure IsAxial (f : PlanesEmbedding m n) : Prop where
  index_mono : Monotone f.index
  im_eq_zero : ∀ i (x : ℝ), (complexMap f i x).im = 0
  strictMono : ∀ i, StrictMono fun x : ℝ => (complexMap f i x).re
  lt_of_lt : ∀ i i', i < i' → f.index i = f.index i' → ∀ x y : ℝ,
    (complexMap f i x).re < (complexMap f i' y).re

theorem isAxial_refl (n : ℕ) : IsAxial (PlanesEmbedding.refl n) := by
  have h : ∀ (i : Fin n) (z : ℂ), complexMap (PlanesEmbedding.refl n) i z = z := fun i z => by
    simp [complexMap, PlanesEmbedding.refl]
  exact ⟨monotone_id, fun i x => by simp [h], fun i x y hxy => by simpa [h] using hxy,
    fun i i' hi e => absurd e hi.ne⟩

theorem IsAxial.ofReal_re {f : PlanesEmbedding m n} (hf : IsAxial f) (i : Fin m) (x : ℝ) :
    ((complexMap f i x).re : ℂ) = complexMap f i x :=
  Complex.ext (by simp) (by simp [hf.im_eq_zero])

theorem IsAxial.comp {f : PlanesEmbedding l m} {g : PlanesEmbedding m n} (hf : IsAxial f)
    (hg : IsAxial g) : IsAxial (f.comp g) := by
  have h : ∀ i (x : ℝ), complexMap (f.comp g) i x =
      complexMap g (f.index i) ((complexMap f i x).re : ℝ) := fun i x => by
    rw [complexMap_comp, Function.comp_apply, hf.ofReal_re]
  refine ⟨hg.index_mono.comp hf.index_mono, fun i x => ?_, fun i x y hxy => ?_,
    fun i i' hi e x y => ?_⟩
  · rw [h]
    exact hg.im_eq_zero _ _
  · simp only [h]
    exact hg.strictMono _ (hf.strictMono i hxy)
  · simp only [h]
    rcases (hf.index_mono hi.le).lt_or_eq with hlt | heq
    · exact hg.lt_of_lt _ _ hlt e _ _
    · rw [← heq]
      exact hg.strictMono _ (hf.lt_of_lt i i' hi heq x y)

/-- The complex linear part of the derivative of an embedding that maps the real axis increasingly
into itself has positive real part. -/
theorem re_linearPart_pos {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) (him : ∀ x : ℝ, (g x).im = 0)
    (hmono : Monotone fun x : ℝ => (g x).re) :
    0 < ((fderiv ℝ g 0 1 - Complex.I * fderiv ℝ g 0 Complex.I) / 2).re := by
  set L := fderiv ℝ g 0
  have hd : HasDerivAt (fun x : ℝ => g x) (L 1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h2 : HasFDerivAt g L ((fun x : ℝ => (x : ℂ)) 0) := by
      simpa using (hg.differentiable 0).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hi : (L 1).im = 0 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).unique
    (by simpa [Function.comp_def, him] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hr : 0 ≤ (L 1).re := by
    rw [show (L 1).re = deriv (fun x : ℝ => (g x).re) 0 from
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv.symm]
    exact hmono.deriv_nonneg
  have hdet := hg.det_pos 0
  rw [show fderiv ℝ g 0 = L from rfl, ← realLinear_eq L, det_realLinear] at hdet
  simp [Complex.normSq_apply, hi] at hdet
  simp
  nlinarith

/-- Framed tuples with centres in increasing real order and framings of positive real part. -/
def IsRow (γ : FramedTuple m) : Prop :=
  (∀ i i', i < i' → (γ.1.1 i).re < (γ.1.1 i').re) ∧ ∀ i, 0 < (γ.2.1 i).re

variable {C : Type*} [Category C] (Φ : FundamentalGroupoid (planes.{u} m ⟶ planes.{u} 1) ⥤ C)

theorem kills_plant_of_isRow {γ : I → FramedTuple m} (hγ : Continuous γ) (hloop : γ 0 = γ 1)
    (hrow : ∀ t, IsRow (γ t)) : Kills Φ fun t => plantHom m (γ t) := by
  have hpos : ∀ (s : I) (a b : ℝ), 0 < a → 0 < b → 0 < (1 - (s : ℝ)) * a + s * b :=
      fun s a b ha hb => by
    rcases s.2.2.eq_or_lt with h | h
    · simp [h, hb]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg s.2.1 hb.le)
  let c : I × I → Fin m → ℂ := fun x i =>
    ((1 - (x.2 : ℝ) : ℝ) : ℂ) * (γ x.1).1.1 i + ((x.2 : ℝ) : ℂ) * (γ 0).1.1 i
  let a : I × I → Fin m → ℂ := fun x i =>
    ((1 - (x.2 : ℝ) : ℝ) : ℂ) * (γ x.1).2.1 i + ((x.2 : ℝ) : ℂ) * (γ 0).2.1 i
  have hc : ∀ x i i', i < i' → (c x i).re < (c x i').re := fun x i i' h => by
    have := hpos x.2 _ _ (sub_pos.2 ((hrow x.1).1 i i' h)) (sub_pos.2 ((hrow 0).1 i i' h))
    simp [c]
    linarith
  have ha : ∀ x i, 0 < (a x i).re := fun x i => by
    simpa [a] using hpos x.2 _ _ ((hrow x.1).2 i) ((hrow 0).2 i)
  have hinj : ∀ x, Function.Injective (c x) := fun x i i' e => by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact (hc x _ _ h).ne (congrArg Complex.re e)
    · exact (hc x _ _ h).ne' (congrArg Complex.re e)
  let G : I × I → FramedTuple m := fun x =>
    (⟨c x, hinj x⟩, ⟨a x, fun i e => by simpa [e] using ha x i⟩)
  have hG : Continuous G := by
    have hγ' : Continuous fun x : I × I => γ x.1 := hγ.comp continuous_fst
    have hs : Continuous fun x : I × I => ((x.2 : ℝ) : ℂ) := by fun_prop
    have hs' : Continuous fun x : I × I => ((1 - (x.2 : ℝ) : ℝ) : ℂ) := by fun_prop
    exact (Continuous.subtype_mk (continuous_pi fun i => (hs'.mul
      ((continuous_point i).comp hγ')).add (hs.mul continuous_const)) _).prodMk
        (Continuous.subtype_mk (continuous_pi fun i => (hs'.mul
          ((continuous_framing i).comp hγ')).add (hs.mul continuous_const)) _)
  have hG0 : ∀ t, G (t, 0) = γ t := fun t =>
    Prod.ext (Subtype.ext (funext fun i => by simp [G, c]))
      (Subtype.ext (funext fun i => by simp [G, a]))
  have hG1 : ∀ t, G (t, 1) = γ 0 := fun t =>
    Prod.ext (Subtype.ext (funext fun i => by simp [G, c]))
      (Subtype.ext (funext fun i => by simp [G, a]))
  refine ((kills_iff_of_homotopy Φ (fun x => plantHom m (G x))
    ((plantHom m).continuous.comp hG) fun s => ?_).2 ?_).congr fun t => congrArg _ (hG0 t)
  · exact congrArg _ (Prod.ext (Subtype.ext (funext fun i => by simp [G, c, hloop]))
      (Subtype.ext (funext fun i => by simp [G, a, hloop])))
  · intro x p hp
    obtain rfl : x = plantHom m (γ 0) := (p.source.symm.trans (hp 0)).trans (congrArg _ (hG1 0))
    rw [show p = Path.refl _ from Path.ext (funext fun t => (hp t).trans (congrArg _ (hG1 t))),
      pathClass_refl, CategoryTheory.Functor.map_id]

/-- A tame loop of axial embeddings is killed by every functor. -/
theorem kills_of_axial {H : I → PlanesEmbedding m 1} (hH : IsTame H) (hloop : H 0 = H 1)
    (hax : ∀ t, IsAxial (H t)) : Kills Φ fun t => (H t).toHom := by
  obtain ⟨γ, hγ, hγ01, hpts, hfr, hiff⟩ := exists_kills_iff_plant Φ (fun t => complexMap (H t))
    (fun t => isPlaneEmbedding_complexMap (H t)) (fun t => complexMap_ne (H t))
    hH.continuous_map (by rw [hloop]) hH.continuous_fderiv
  have h := hiff.2 (kills_plant_of_isRow Φ hγ hγ01 fun t => ⟨fun i i' hi => ?_, fun i => ?_⟩)
  · simpa only [ofComplex_complexMap] using h
  · rw [hpts, hpts]
    simpa using (hax t).lt_of_lt i i' hi (Subsingleton.elim _ _) 0 0
  · rw [hfr]
    exact re_linearPart_pos (isPlaneEmbedding_complexMap _ i) ((hax t).im_eq_zero i)
      ((hax t).strictMono i).monotone

/-- Tame paths of axial embeddings with the same ends are homotopic. -/
theorem pathClass_eq_of_axial {a b : planes.{u} m ⟶ planes.{u} 1} (p q : Path a b)
    {P Q : I → PlanesEmbedding m 1} (hP : IsTame P) (hQ : IsTame Q) (hPA : ∀ t, IsAxial (P t))
    (hQA : ∀ t, IsAxial (Q t)) (hp : ∀ t, p t = (P t).toHom) (hq : ∀ t, q t = (Q t).toHom)
    (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : pathClass p = pathClass q :=
  map_eq_of_kills (Φ := 𝟭 _) (S := IsAxial) (fun _ hH hloop hax => kills_of_axial _ hH hloop hax)
    p q hP hQ hPA hQA hp hq h0 h1

end FactorizationHomology.Bridge

end
