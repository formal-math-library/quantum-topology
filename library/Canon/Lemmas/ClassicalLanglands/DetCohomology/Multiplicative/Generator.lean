import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Product

/-!
# Generators of the determinant line

A resolution over an affine open `W` gives on every open inside `W` a free generator of the
determinant line, with value `1` at the resolution. The product of two generators is, up to a
sign, the generator of an extension, so the pairing of determinants is bijective on tensor
products over such opens.

## Main statements

* `AlgebraicGeometry.DetCohomology.bijective_smul_generator`.
* `AlgebraicGeometry.DetCohomology.bijective_lift_productPairing`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules} {W : S.left.affineOpens}
  {V : S.left.Opens}

/-- The section of the determinant line over an open inside `W` with value `1` at a resolution
over `W`. -/
def generator (b : Resolution E W) (hV : V ≤ W.1) : sections E V :=
  ⟨fun p a => transition (b.restrict (p.2.trans hV)).res a.res,
    fun V' W' hV' h a => by
      dsimp only
      rw [resFun_transition, Resolution.restrict_restrict],
    fun V' hV' a a' δ hd => by
      dsimp only
      rw [eq_transition_of_isTransition a.isQuasiIso_self a'.isQuasiIso_self hd, mul_comm,
        transition_mul]⟩

/-- Generators restrict to generators. -/
theorem restrictSections_generator (b : Resolution E W) (hV : V ≤ W.1) {V' : S.left.Opens}
    (h : V' ≤ V) : restrictSections h (generator b hV) = generator b (h.trans hV) :=
  rfl

/-- The value of a generator at the restriction of its resolution. -/
theorem generator_apply_self (b : Resolution E W) (hV : V ≤ W.1) {W' : S.left.affineOpens}
    (h : W'.1 ≤ V) : (generator b hV).1 ⟨W', h⟩ (b.restrict (h.trans hV)) = 1 :=
  transition_self _

/-- The determinant line is free on a generator. -/
theorem bijective_smul_generator (b : Resolution E W) (hV : V ≤ W.1) :
    Function.Bijective fun r : Γ(S.left, V) => r • generator b hV := by
  let O : TopCat.Sheaf CommRingCat.{u} S.left := ⟨S.left.presheaf, S.left.IsSheaf⟩
  have cover : ∀ U : S.left.Opens, U ≤ ⨆ p : {p : S.left.affineOpens // p.1 ≤ U}, p.1.1 :=
    fun U x hx => by
      obtain ⟨W', hW', hxW', hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens hx
      exact Opens.mem_iSup.2 ⟨⟨⟨W', hW'⟩, hle⟩, hxW'⟩
  have local_eq : ∀ (U : S.left.Opens) (x y : Γ(S.left, U)),
      (∀ p : {p : S.left.affineOpens // p.1 ≤ U}, resFun p.2 x = resFun p.2 y) → x = y :=
    fun U x y h => O.eq_of_locally_eq' (fun p : {p : S.left.affineOpens // p.1 ≤ U} => p.1.1) U
      (fun p => homOfLE p.2) (cover U) x y h
  refine ⟨fun r r' h => local_eq V r r' fun p => ?_, fun ω => ?_⟩
  · have e := congrFun (congrFun (congrArg Subtype.val h) p) (b.restrict (p.2.trans hV))
    rwa [smul_apply, smul_apply, generator_apply_self, mul_one, mul_one] at e
  · obtain ⟨r, hr, -⟩ := O.existsUnique_gluing'
      (fun p : {p : S.left.affineOpens // p.1 ≤ V} => p.1.1) V (fun p => homOfLE p.2) (cover V)
      (fun p => ω.1 p (b.restrict (p.2.trans hV))) (fun p q => local_eq _ _ _ fun t => by
        have hp : t.1.1 ≤ p.1.1 := t.2.trans inf_le_left
        have hq : t.1.1 ≤ q.1.1 := t.2.trans inf_le_right
        refine (resFun_resFun (inf_le_left : p.1.1 ⊓ q.1.1 ≤ p.1.1) t.2 _).trans ?_
        refine Eq.trans ?_ (resFun_resFun (inf_le_right : p.1.1 ⊓ q.1.1 ≤ q.1.1) t.2 _).symm
        rw [ω.2.1 p.1 t.1 p.2 hp, ω.2.1 q.1 t.1 q.2 hq, Resolution.restrict_restrict,
          Resolution.restrict_restrict])
    refine ⟨r, Subtype.ext (funext₂ fun p a => ?_)⟩
    show resFun p.2 r * transition _ a.res = ω.1 p a
    rw [sections_apply ω p.2 (b.restrict (p.2.trans hV)) a, mul_comm]
    exact congrArg (_ * ·) (hr p)

variable {T : ShortComplex (Total f S).Modules}
  (hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g))

/-- The product of two generators is the generator of an extension times its sign. -/
theorem isProductSection_generator {a' : Resolution T.X₁ W} {a'' : Resolution T.X₃ W}
    (A : FrameExtension T a'.toFrame a''.toFrame) (hV : V ≤ W.1) :
    IsProductSection hT (generator a' hV) (generator a'' hV)
      (resFun hV (extensionSign a'.toFrame a''.toFrame) • generator (A.resolution hT) hV) := by
  intro V' hV' b' b'' B
  let A' : FrameExtension T (a'.restrict (hV'.trans hV)).toFrame
      (a''.restrict (hV'.trans hV)).toFrame := A.restrict (hV'.trans hV)
  have h := A'.transition_eq B (hT V') (a'.restrict _).isQuasiIso_self
    (a''.restrict _).isQuasiIso_self b'.isQuasiIso_self b''.isQuasiIso_self
  have hs := extensionSign_mul_self b'.toFrame b''.toFrame
  rw [smul_apply, resFun_resFun, resFun_extensionSign]
  show _ * transition ((A.resolution hT).restrict _).res _ =
    _ * (transition (a'.restrict _).res b'.res * transition (a''.restrict _).res b''.res)
  rw [A.resolution_restrict hT]
  set s := extensionSign (a'.restrict (hV'.trans hV)).toFrame (a''.restrict (hV'.trans hV)).toFrame
  set t := extensionSign b'.toFrame b''.toFrame
  show s * transition (A'.resolution hT).res (B.resolution hT).res = _
  replace h : s * t * transition (A'.resolution hT).res (B.resolution hT).res =
    transition (a'.restrict (hV'.trans hV)).res b'.res *
      transition (a''.restrict (hV'.trans hV)).res b''.res := h
  linear_combination (-(s * transition (A'.resolution hT).res (B.resolution hT).res)) * hs + t * h

variable (h' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₁ V))
  (h'' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₃ V))

/-- Inside an open with resolutions of the outer terms the pairing identifies the tensor product
of the outer lines with the middle one. -/
theorem bijective_lift_productPairing {a' : Resolution T.X₁ W} {a'' : Resolution T.X₃ W}
    (A : FrameExtension T a'.toFrame a''.toFrame) (hV : V ≤ W.1) :
    Function.Bijective (TensorProduct.lift (productPairing hT V h' h'')) := by
  set s := resFun hV (extensionSign a'.toFrame a''.toFrame)
  set g := generator (A.resolution hT) hV
  have hs : s * s = 1 := by rw [← map_mul, extensionSign_mul_self, map_one]
  have hg : ∀ c : Γ(S.left, V), TensorProduct.lift (productPairing hT V h' h'')
      (c • (generator a' hV ⊗ₜ[Γ(S.left, V)] generator a'' hV)) = (c * s) • g := fun c => by
    rw [map_smul, TensorProduct.lift.tmul,
      ← (isProductSection_generator hT A hV).eq_productPairing hT _ _ h' h'', mul_smul]
  have htop : ∀ z : sections T.X₁ V ⊗[Γ(S.left, V)] sections T.X₃ V,
      ∃ c : Γ(S.left, V), z = c • (generator a' hV ⊗ₜ[Γ(S.left, V)] generator a'' hV) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (zero_smul _ _).symm⟩
    | tmul x y =>
      obtain ⟨r, rfl⟩ := (bijective_smul_generator a' hV).2 x
      obtain ⟨r', rfl⟩ := (bijective_smul_generator a'' hV).2 y
      exact ⟨r * r', by rw [TensorProduct.smul_tmul_smul]⟩
    | add x y hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hy
      exact ⟨c + c', (add_smul _ _ _).symm⟩
  refine ⟨fun z z' h => ?_, fun ω => ?_⟩
  · obtain ⟨c, rfl⟩ := htop z
    obtain ⟨c', rfl⟩ := htop z'
    rw [hg, hg] at h
    have e := (bijective_smul_generator (A.resolution hT) hV).1 h
    have : c = c' := by
      calc c = c * s * s := by rw [mul_assoc, hs, mul_one]
        _ = c' * s * s := by rw [e]
        _ = c' := by rw [mul_assoc, hs, mul_one]
    rw [this]
  · obtain ⟨r, rfl⟩ := (bijective_smul_generator (A.resolution hT) hV).2 ω
    exact ⟨(r * s) • (generator a' hV ⊗ₜ[Γ(S.left, V)] generator a'' hV), by
      rw [hg, mul_assoc, hs, mul_one]⟩

end AlgebraicGeometry.DetCohomology
