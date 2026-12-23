import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Mathlib.Topology.Homotopy.HomotopyGroup

open CategoryTheory unitInterval
universe w v u
noncomputable section
namespace ContinuousMap
variable {X K Z A B : Type u} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Z]
  [TopologicalSpace A] [TopologicalSpace B]
/-- Exponential law for based spaces: for `K` locally compact, currying identifies continuous
maps `X × K → Z` that send `{x₀} × K ∪ X × {k₀}` to `z₀` with continuous maps
`X → C(K, Z)` satisfying the same condition, i.e. based maps out of the smash product with
based maps into the based mapping space. The source also makes a remark about the analogue
for simplicial sets.
Catalogue: ht-def-exponential-law-tensor-hom-adjunction-for-based-spaces. -/
def smashCurry [LocallyCompactSpace K] (x₀ : X) (k₀ : K) (z₀ : Z) :
    {f : C(X × K, Z) // ∀ x k, x = x₀ ∨ k = k₀ → f (x, k) = z₀} ≃
      {g : C(X, C(K, Z)) // ∀ x k, x = x₀ ∨ k = k₀ → g x k = z₀} where
  toFun f := ⟨f.1.curry, f.2⟩
  invFun g := ⟨g.1.uncurry, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identifications of the reduced mapping cone on `I × A ⊕ B`: `0 ∧ a`, `t ∧ a₀` and
`f a₀` are the basepoint and `1 ∧ a ~ f a`.
See more: Schwede, Symmetric spectra, equation (2.10).
Catalogue: ht-def-mapping-cone-2. -/
def ReducedConeRel (f : C(A, B)) (a₀ : A) : I × A ⊕ B → I × A ⊕ B → Prop
  | .inl (t, a), .inr b => (t = 0 ∧ b = f a₀) ∨ (a = a₀ ∧ b = f a₀) ∨ (t = 1 ∧ b = f a)
  | _, _ => False

/-- The reduced mapping cone `C(f) = ([0,1] ∧ A) ∪_f B` of a based map `f : (A, a₀) → (B, f a₀)`:
the quotient of `I × A ⊔ B` by `ReducedConeRel`, based at the class of `f a₀`. For a morphism
`f : X → Y` of spectra with levels `f_n : X_n → Y_n`, the space `C(f_n)` is level `n` of the
mapping cone `C(f)`.
See more: Schwede, Symmetric spectra, equations (2.8) and (2.10).
Catalogue: ht-def-mapping-cone-2. -/
abbrev ReducedCone (f : C(A, B)) (a₀ : A) : Type u := Quot (ReducedConeRel f a₀)

/-- The inclusion `i : B → C(f)`, `b ↦ [b]`.
See more: Schwede, Symmetric spectra, equation (2.10).
Catalogue: ht-def-mapping-cone-2. -/
def mappingConeIncl (f : C(A, B)) (a₀ : A) : C(B, ReducedCone f a₀) :=
  ⟨fun b => Quot.mk _ (.inr b), continuous_quot_mk.comp continuous_inr⟩

/-- The projection `p : C(f) → S¹ ∧ A` collapsing `B`: `[t ∧ a] ↦ [a, t]`, `[b] ↦ *`. The source
writes `S¹ ∧ A` with the circle factor first, `p(x ∧ a) = t(x) ∧ a` for `t : [0,1]/{0,1} ≅ S¹`;
here the circle factor is second (`PointedTopCat`'s carrier `A × I`) and the circle coordinate is
`x` itself, unreversed. The space-level `p` is printed after (2.8), before Lemma 2.9.
See more: Schwede, Symmetric spectra, equation (2.10).
Catalogue: ht-def-mapping-cone-2. -/
def mappingConeProj (f : C(A, B)) (a₀ : A) : C(ReducedCone f a₀,
    Quot fun p q : A × I => PointedTopCat.SuspensionCollapsed a₀ p ∧
      PointedTopCat.SuspensionCollapsed a₀ q) :=
  ⟨Quot.lift (Sum.elim (fun p => Quot.mk _ (p.2, p.1)) fun _ => Quot.mk _ (a₀, 0)) (by
      rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
      all_goals try exact h.elim
      refine Quot.sound ⟨?_, .inr (.inl rfl)⟩
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inr (.inl rfl), .inl rfl, .inr (.inr rfl)]),
    continuous_quot_lift _ ((continuous_quot_mk.comp (continuous_snd.prodMk continuous_fst)).sumElim
      continuous_const)⟩

/-- The homotopy fibre `F(f) = ∗ ×_B B^{[0,1]} ×_B A` of `f : (A, a₀) → (B, f a₀)`: pairs `(λ, a)`
of a path `λ` in `B` with `λ(0) = f a₀` and `λ(1) = f a`, based at `(const, a₀)`; `F(f_n)` is level
`n` of the homotopy fibre of a morphism of spectra.
See more: Schwede, Symmetric spectra, equation (2.14).
Catalogue: ht-def-homotopy-fiber-3. -/
abbrev HomotopyFiber (f : C(A, B)) (a₀ : A) : Type u :=
  {p : C(I, B) × A // p.1 0 = f a₀ ∧ p.1 1 = f p.2}

/-- The inclusion `i : Ω B → F(f)`, `ω ↦ (ω, a₀)`.
See more: Schwede, Symmetric spectra, equation (2.14).
Catalogue: ht-def-homotopy-fiber-3. -/
def homotopyFiberIncl (f : C(A, B)) (a₀ : A) : C(Path (f a₀) (f a₀), HomotopyFiber f a₀) :=
  ⟨fun ω => ⟨((ω : C(I, B)), a₀), ω.source, ω.target⟩,
    (continuous_induced_dom.prodMk continuous_const).subtype_mk _⟩

/-- The projection `p : F(f) → A`, `(λ, a) ↦ a`.
See more: Schwede, Symmetric spectra, equation (2.14).
Catalogue: ht-def-homotopy-fiber-3. -/
def homotopyFiberProj (f : C(A, B)) (a₀ : A) : C(HomotopyFiber f a₀, A) :=
  ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The map `h̄ : [0,1] × F(f) → C(f)`, `(t, λ, a) ↦ 2t ∧ a` for `t ≤ 1/2` and `λ(2 − 2t)` for
`t ≥ 1/2`; it sends `t = 0, 1` to the basepoint, so induces `h : S¹ ∧ F(f) → C(f)`, levelwise the
comparison `S¹ ∧ F(f) → C(f)` of a morphism of spectra.
See more: Schwede, Symmetric spectra, equation (2.16).
Catalogue: ht-con-comparison-map-between-homotopy-fiber-and-mapping-cone. -/
def fiberConeComparison (f : C(A, B)) (a₀ : A) : C(I × HomotopyFiber f a₀, ReducedCone f a₀) where
  toFun p := if (p.1 : ℝ) ≤ 1 / 2
    then Quot.mk _ (.inl (Set.projIcc 0 1 zero_le_one (2 * p.1), p.2.1.2))
    else Quot.mk _ (.inr (p.2.1.1 (Set.projIcc 0 1 zero_le_one (2 - 2 * p.1))))
  continuous_toFun := by
    have hP := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · exact continuous_quot_mk.comp (continuous_inl.comp ((hP.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    · exact continuous_quot_mk.comp (continuous_inr.comp (continuous_eval.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (hP.comp (continuous_const.sub
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))))))
    · intro p (hp : (p.1 : ℝ) = 1 / 2)
      rw [Set.projIcc_of_right_le _ (by rw [hp]; norm_num : (1 : ℝ) ≤ 2 * p.1),
        Set.projIcc_of_right_le _ (by rw [hp]; norm_num : (1 : ℝ) ≤ 2 - 2 * p.1)]
      exact Quot.sound (.inr (.inr ⟨rfl, p.2.2.2⟩))

/-- The comparison `h : S¹ ∧ F(f) → C(f)`, `h[λ, a, t] = h̄(t, λ, a)`, on `PointedTopCat`'s
suspension carrier `F(f) × I` (basepoint `(const, a₀)`): `h̄` kills `{0,1} × F(f) ∪ I × {base}`.
`S¹ ∧ −` is written with the circle coordinate second, `[x, t]`, and `t` unreversed.
See more: Schwede, Symmetric spectra, equation (2.16).
Catalogue: ht-con-comparison-map-between-homotopy-fiber-and-mapping-cone. -/
def fiberConeComparisonSusp (f : C(A, B)) (a₀ : A) : C(Quot fun p q : HomotopyFiber f a₀ × I =>
    PointedTopCat.SuspensionCollapsed (⟨(const I (f a₀), a₀), rfl, rfl⟩ : HomotopyFiber f a₀) p ∧
      PointedTopCat.SuspensionCollapsed (⟨(const I (f a₀), a₀), rfl, rfl⟩ : HomotopyFiber f a₀) q,
    ReducedCone f a₀) :=
  ⟨Quot.lift (fun p => fiberConeComparison f a₀ (p.2, p.1)) (by
      have h : ∀ p : HomotopyFiber f a₀ × I, PointedTopCat.SuspensionCollapsed
          ⟨(const I (f a₀), a₀), rfl, rfl⟩ p →
            fiberConeComparison f a₀ (p.2, p.1) = Quot.mk _ (.inr (f a₀)) := by
        rintro ⟨x, t⟩ (rfl | rfl | rfl)
        · show (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
          split_ifs
          exacts [Quot.sound (.inr (.inl ⟨rfl, rfl⟩)), rfl]
        · show (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
          rw [if_pos (by norm_num), Set.projIcc_of_le_left _ (by norm_num)]
          exact Quot.sound (.inl ⟨rfl, rfl⟩)
        · show (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
          rw [if_neg (by norm_num), Set.projIcc_of_le_left _ (by norm_num)]
          exact congrArg (fun b => Quot.mk _ (Sum.inr b)) x.2.1
      exact fun p q hpq => (h p hpq.1).trans (h q hpq.2).symm),
    continuous_quot_lift _ ((fiberConeComparison f a₀).continuous.comp continuous_swap)⟩

end ContinuousMap

namespace GenLoop
variable {X : Type u} [TopologicalSpace X] {x : X} {d : ℕ}
/-- The level map of the loop homomorphism `α : π_{k+n}(ΩXₙ) → π_{1+k+n} Xₙ` on cubes:
`f : (Iᵈ, ∂) → (ΩX, const)` goes to `f̂(s, t) = f(t)(s)`, the loop coordinate `s` first.
See more: Schwede, Symmetric spectra, equations (2.3)-(2.4).
Catalogue: ht-con-loop-homomorphism-on-naive-homotopy-groups. -/
def loopCube (p : GenLoop (Fin d) (Path x x) (Path.refl x)) : GenLoop (Fin (d + 1)) X x :=
  ⟨⟨fun t => p.1 (Fin.tail t) (t 0), continuous_eval.comp ((p.1.continuous.comp
      (continuous_pi fun i => continuous_apply i.succ)).prodMk (continuous_apply 0))⟩,
    fun t ⟨i, hi⟩ => by
      show p.1 (Fin.tail t) (t 0) = x
      cases i using Fin.cases with
      | zero => rcases hi with h | h <;> rw [h]; exacts [(p.1 _).source, (p.1 _).target]
      | succ j => rw [p.2 (Fin.tail t) ⟨j, hi⟩]; rfl⟩

/-- The level map of the suspension homomorphism `S¹ ∧ − : π_{k+n} Xₙ → π_{1+k+n}(S¹ ∧ Xₙ)` on
cubes, `t ↦ [p(t₂, …), t₁]`, the suspension coordinate first.
See more: Schwede, Symmetric spectra, p. 24, unnumbered, and diagram (2.5).
Catalogue: ht-con-suspension-homomorphism-on-naive-homotopy-groups. -/
def suspCube (p : GenLoop (Fin d) X x) : GenLoop (Fin (d + 1)) (Quot fun a b : X × I =>
    PointedTopCat.SuspensionCollapsed x a ∧ PointedTopCat.SuspensionCollapsed x b)
      (Quot.mk _ (x, 0)) :=
  ⟨⟨fun t => Quot.mk _ (p.1 (Fin.tail t), t 0), continuous_quot_mk.comp ((p.1.continuous.comp
      (continuous_pi fun i => continuous_apply i.succ)).prodMk (continuous_apply 0))⟩,
    fun t ⟨i, hi⟩ => Quot.sound ⟨by
      cases i using Fin.cases with
      | zero => exact .inr hi
      | succ j => exact .inl (p.2 (Fin.tail t) ⟨j, hi⟩), .inr (.inl rfl)⟩⟩

end GenLoop

namespace HomotopyGroup
variable {X : Type u} [TopologicalSpace X] {x : X} {d : ℕ}
/-- The loop homomorphism on homotopy classes, `π_d(ΩX, const) → π_{d+1}(X, x)`, `[f] ↦ [f̂]`
with `f̂ = GenLoop.loopCube f`; a homotopy `H` rel `∂` goes to `(s, t) ↦ H(s, t₂, …)(t₁)`.
This is the level map (2.3) only, as a map of sets of classes, with one space `X` in place of
`Xₙ`; the loop coordinate is the first cube coordinate `t₁`, the coordinate called `s` in
Schwede's formula for the level map.
The map (2.4) on colimits, `α : π̂_k(ΩX) → π̂_{1+k} X`, is
carried by `SymmetricSpectrum.HomotopySetting.naiveLoop`.
It belongs to a setting over any category `C`; nothing in this module ties it to `loopMap`.
See more: Schwede, Symmetric spectra, equations (2.3)-(2.4).
Catalogue: ht-con-loop-homomorphism-on-naive-homotopy-groups. -/
def loopMap : HomotopyGroup (Fin d) (Path x x) (Path.refl x) → HomotopyGroup (Fin (d + 1)) X x :=
  Quotient.map GenLoop.loopCube fun p _ ⟨H⟩ => ⟨{
    toFun := fun s => H (s.1, Fin.tail s.2) (s.2 0)
    continuous_toFun := continuous_eval.comp ((H.continuous.comp (continuous_fst.prodMk
      ((continuous_pi fun i : Fin d => continuous_apply i.succ).comp continuous_snd))).prodMk
        ((continuous_apply (0 : Fin (d + 1))).comp continuous_snd))
    map_zero_left := fun t => congrArg (fun γ : Path x x => γ (t 0)) (H.apply_zero _)
    map_one_left := fun t => congrArg (fun γ : Path x x => γ (t 0)) (H.apply_one _)
    prop' := fun s t ⟨i, hi⟩ => by
      show H (s, Fin.tail t) (t 0) = p.1 (Fin.tail t) (t 0)
      cases i using Fin.cases with
      | zero => rcases hi with h | h <;> rw [h]
                exacts [(H _).source.trans (p.1 _).source.symm,
                  (H _).target.trans (p.1 _).target.symm]
      | succ j => rw [H.eq_fst s ⟨j, hi⟩] }⟩

/-- The suspension homomorphism on homotopy classes, `π_d(X, x) → π_{d+1}(S¹ ∧ X, *)`,
`[p] ↦ [GenLoop.suspCube p]`; a homotopy `H` rel `∂` goes to `(s, t) ↦ [H(s, t₂, …), t₁]`.
This is only the level map of p. 24, given by smashing with the circle, as a map of sets of
classes, with one space `X` in place of `Xₙ`; the suspension coordinate is the first cube
coordinate `t₁`. Not claimed: that `suspMap` is bijective.
Proposition 2.6, p. 24, makes a statement about the maps on colimits; it is not formalized here.
The map on colimits, `S¹ ∧ − : π̂_k X → π̂_{1+k}(S¹ ∧ X)`, is
carried by `SymmetricSpectrum.HomotopySetting.naiveSusp`.
It belongs to a setting over any category `C`; nothing in this module ties it to `suspMap`.
See more: Schwede, Symmetric spectra, p. 24, unnumbered, and diagram (2.5).
Catalogue: ht-con-suspension-homomorphism-on-naive-homotopy-groups. -/
def suspMap : HomotopyGroup (Fin d) X x → HomotopyGroup (Fin (d + 1)) (Quot fun a b : X × I =>
    PointedTopCat.SuspensionCollapsed x a ∧ PointedTopCat.SuspensionCollapsed x b)
      (Quot.mk _ (x, 0)) :=
  Quotient.map GenLoop.suspCube fun p _ ⟨H⟩ => ⟨{
    toFun := fun s => Quot.mk _ (H (s.1, Fin.tail s.2), s.2 0)
    continuous_toFun := continuous_quot_mk.comp ((H.continuous.comp (continuous_fst.prodMk
      ((continuous_pi fun i : Fin d => continuous_apply i.succ).comp continuous_snd))).prodMk
        ((continuous_apply (0 : Fin (d + 1))).comp continuous_snd))
    map_zero_left := fun t => congrArg (fun y => Quot.mk _ (y, t 0)) (H.apply_zero _)
    map_one_left := fun t => congrArg (fun y => Quot.mk _ (y, t 0)) (H.apply_one _)
    prop' := fun s t ⟨i, hi⟩ => by
      show Quot.mk _ (H (s, Fin.tail t), t 0) = Quot.mk _ (p.1 (Fin.tail t), t 0)
      cases i using Fin.cases with
      | zero => exact Quot.sound ⟨.inr hi, .inr hi⟩
      | succ j => rw [H.eq_fst s ⟨j, hi⟩] }⟩

end HomotopyGroup

namespace SymmetricSpectrum.HomotopySetting
variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)
/-- The naive connecting map `δ = (S¹ ∧ −)⁻¹ ∘ p_* : π̂_{1+k} C(f) → π̂_k X`, given that the
suspension homomorphism is invertible at `X`.
See more: Schwede, Symmetric spectra, equation (2.11).
Catalogue: ht-con-connecting-homomorphism-mapping-cone-cofiber-sequence-2. -/
def naiveConeConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y) [IsIso ((S.naiveSusp k).app X)] :
    (S.naive (1 + k)).obj (S.cone.obj (Arrow.mk f)) ⟶ (S.naive k).obj X :=
  (S.naive (1 + k)).map (S.coneProj.app (Arrow.mk f)) ≫ (asIso ((S.naiveSusp k).app X)).inv

/-- The naive connecting map `δ = i_* ∘ α⁻¹ : π̂_{1+k} Y → π̂_k F(f)`.
See more: Schwede, Symmetric spectra, equation (2.15).
Catalogue: ht-con-connecting-homomorphism-fiber-sequence-2. -/
def naiveFiberConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (S.naive (1 + k)).obj Y ⟶ (S.naive k).obj (S.fiber.obj (Arrow.mk f)) :=
  (S.naiveLoop k).inv.app Y ≫ (S.naive k).map (S.fiberIncl.app (Arrow.mk f))

/-- The connecting map `δ = δ_{C(f)} ∘ c_*⁻¹ : π̂_{1+k}(Y/X) → π̂_k X` of a collapse
`c : C(f) → Y/X` inducing isomorphisms on `π̂_*` (a level equivalence when `f` is levelwise an
h-cofibration).
See more: Schwede, Symmetric spectra, p. 28, unnumbered.
Catalogue: ht-con-connecting-map-for-a-levelwise-h-cofibration-quotient. -/
def naiveQuotientConnecting (k : ℤ) {X Y Q : C} (f : X ⟶ Y) (c : S.cone.obj (Arrow.mk f) ⟶ Q)
    [IsIso ((S.naiveSusp k).app X)] [IsIso ((S.naive (1 + k)).map c)] :
    (S.naive (1 + k)).obj Q ⟶ (S.naive k).obj X :=
  (asIso ((S.naive (1 + k)).map c)).inv ≫ S.naiveConeConnecting k f

end SymmetricSpectrum.HomotopySetting
