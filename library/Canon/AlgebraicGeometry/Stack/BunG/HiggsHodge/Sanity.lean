import Canon.AlgebraicGeometry.Stack.BunG.HiggsHodge
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.GmCoefficient
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.Scaling
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.ZeroCoefficient

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj
open AlgebraicGeometry

namespace HiggsHodgeSanity

section Stack

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}

/-- Every point of `Bun_𝒢` underlies a point of `Higgs_𝒢`: the zero Higgs field.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsStack.exists_toBun_eq (a : Bun p 𝒢) : ∃ E : HiggsStack p A, E.toBun = a := by
  have : IsModHom 𝒢 (toUnit a.torsor.tot ≫ ζ[A.tot]) := ⟨by
    change _ = 𝒢 ◁ (toUnit a.torsor.tot ≫ ζ[A.tot]) ≫ ModObj.smul (M := 𝒢) (X := A.tot)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, A.smul_zero, ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact toUnit_unique _ _⟩
  exact ⟨⟨a, toUnit _ ≫ ζ[A.tot]⟩, rfl⟩

/-- Degenerate case `A = 0` (`Ω = 0`): for a terminal coefficient scheme the forgetful functor
`E ↦ E.toBun`, `Higgs_𝒢 ⥤ Bun_𝒢`, is an equivalence.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsStack.isEquivalence_forget_of_isTerminal (hA : IsTerminal A.tot) :
    (Bun.WithEquivariantSection.forget (p := p) (𝒢 := 𝒢) (𝒱 := A.tot)).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext h⟩
  full := ⟨fun {a b} f => ⟨⟨f, hA.hom_ext _ _⟩, rfl⟩⟩
  essSurj := ⟨fun a => by
    obtain ⟨E, hE⟩ := HiggsStack.exists_toBun_eq (A := A) a
    exact ⟨E, ⟨eqToIso hE⟩⟩⟩

/-- An equivariant `θ : P → A` on a torsor with a section `s` is `x ↦ g(x) · θ(s(π x))`. -/
private lemma eq_lift_smul_section {Y : Over X} (P : Scheme.Torsor 𝒢 Y) (θ : P.tot ⟶ A.tot)
    [IsModHom 𝒢 θ] (s : Y ⟶ P.tot) (hs : s ≫ P.proj = 𝟙 _) :
    ∃ g : P.tot ⟶ 𝒢, θ = lift g (P.proj ≫ s ≫ θ) ≫ ModObj.smul (M := 𝒢) (X := A.tot) := by
  have := P.isIso_act
  let d : pullback P.proj P.proj ⟶ 𝒢 := inv (pullback.lift _ _ P.smul_proj) ≫ fst 𝒢 P.tot
  have h2 : inv (pullback.lift _ _ P.smul_proj) ≫ snd 𝒢 P.tot = pullback.snd P.proj P.proj := by
    rw [IsIso.inv_comp_eq, pullback.lift_snd]
  have hd : lift d (pullback.snd P.proj P.proj) = inv (pullback.lift _ _ P.smul_proj) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [d, h2]
  have hdiv : lift d (pullback.snd P.proj P.proj) ≫ ModObj.smul (M := 𝒢) (X := P.tot) =
      pullback.fst P.proj P.proj := by
    rw [hd, IsIso.inv_comp_eq, pullback.lift_fst]
  let l : P.tot ⟶ pullback P.proj P.proj :=
    pullback.lift (𝟙 _) (P.proj ≫ s)
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hl : lift (l ≫ d) (P.proj ≫ s) ≫ ModObj.smul (M := 𝒢) (X := P.tot) = 𝟙 _ := by
    have : lift (l ≫ d) (P.proj ≫ s) = l ≫ lift d (pullback.snd P.proj P.proj) := by
      rw [comp_lift, pullback.lift_snd]
    rw [this, Category.assoc, hdiv, pullback.lift_fst]
  have hθ : ModObj.smul (M := 𝒢) (X := P.tot) ≫ θ =
      𝒢 ◁ θ ≫ ModObj.smul (M := 𝒢) (X := A.tot) := IsModHom.smul_hom
  refine ⟨l ≫ d, ?_⟩
  calc θ = (lift (l ≫ d) (P.proj ≫ s) ≫ ModObj.smul (M := 𝒢) (X := P.tot)) ≫ θ := by
        rw [hl, Category.id_comp]
    _ = _ := by rw [Category.assoc, hθ, ← Category.assoc, lift_whiskerLeft, Category.assoc]

/-- Equivariance: along a section `s` of the torsor, `θ(x) = g(x) · θ(s(π x))` for some
`g : P → 𝒢`, so a Higgs field is determined by its values on `s`.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsStack.field_eq_smul_section (E : HiggsStack p A)
    (s : (Over.pullback p).obj E.toBun.base ⟶ E.toBun.torsor.tot)
    (hs : s ≫ E.toBun.torsor.proj = 𝟙 _) :
    ∃ g : E.toBun.torsor.tot ⟶ 𝒢, E.sec =
      lift g (E.toBun.torsor.proj ≫ s ≫ E.sec) ≫ ModObj.smul (M := 𝒢) (X := A.tot) :=
  eq_lift_smul_section E.toBun.torsor E.sec s hs

/-- The Hitchin action preserves `Higgs_𝒢`: for a function `λ` on `X ×_S T`, the field
`λθ : x ↦ λ(π x) · θ(x)` is again `𝒢`-equivariant, so `(P, λθ)` is a point of `Higgs_𝒢`.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsStack.isModHom_scalar_smul (E : HiggsStack p A)
    (l : (Over.pullback p).obj E.toBun.base ⟶ affineLineOver X) :
    IsModHom 𝒢 (lift (E.toBun.torsor.proj ≫ l) E.sec ≫
      ModObj.smul (M := affineLineOver X) (X := A.tot)) := by
  constructor
  have h1 : ModObj.smul (M := 𝒢) (X := E.toBun.torsor.tot) ≫ E.sec =
      𝒢 ◁ E.sec ≫ ModObj.smul (M := 𝒢) (X := A.tot) := IsModHom.smul_hom
  change _ = 𝒢 ◁ (lift (E.toBun.torsor.proj ≫ l) E.sec ≫
    ModObj.smul (M := affineLineOver X) (X := A.tot)) ≫ ModObj.smul (M := 𝒢) (X := A.tot)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, A.scalar_smul_comm, ← Category.assoc,
    ← Category.assoc, comp_lift]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.assoc, whiskerLeft_snd_assoc]
    rw [← Category.assoc, E.toBun.torsor.smul_proj, Category.assoc]
  · simp only [lift_snd, h1, Category.assoc]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The Hitchin action fixes the zero Higgs field: `λ · 0 = 0` for every scalar `λ`, so
`θ = 0` (the locus `Bun_𝒢 ⊆ Higgs_𝒢`) is fixed.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsCoefficient.scalar_smul_zero {T : Over X} (l : T ⟶ affineLineOver X) :
    lift l (toUnit T ≫ ζ[A.tot]) ≫ ModObj.smul (M := affineLineOver X) (X := A.tot) =
      toUnit T ≫ ζ[A.tot] := by
  have h0 : toUnit T ≫ ζ[A.tot] = 0 := by
    rw [AddMonObj.zero_eq_zero, AddMonObj.comp_zero]
  rw [h0]
  set z := lift l (0 : T ⟶ A.tot) ≫ ModObj.smul (M := affineLineOver X) (X := A.tot)
  have hz : z + z = z := by
    have : z + z = lift l (lift (0 : T ⟶ A.tot) 0) ≫
        (affineLineOver X ◁ σ[A.tot] ≫ ModObj.smul (M := affineLineOver X) (X := A.tot)) := by
      rw [A.scalar_smul_add, Hom.add_def, ← Category.assoc, comp_lift]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [z]
    rw [this, ← Category.assoc, lift_whiskerLeft, ← Hom.add_def, add_zero]
  exact add_eq_left.mp hz

/-- Linearity in the scalar: `0 · θ = 0` for every `θ`, so the Hitchin action `λθ` tends to the
zero Higgs field as `λ → 0` (the limit lands in `Bun_𝒢 ⊆ Higgs_𝒢`); a trivial scalar action
`λθ = θ` is excluded.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsCoefficient.zero_smul {T : Over X} (θ : T ⟶ A.tot) :
    lift (toUnit T ≫ ζ[affineLineOver X]) θ ≫ ModObj.smul (M := affineLineOver X) (X := A.tot) =
      toUnit T ≫ ζ[A.tot] := by
  have h0 : toUnit T ≫ ζ[affineLineOver X] = 0 := by
    rw [AddMonObj.zero_eq_zero, AddMonObj.comp_zero]
  have h0' : toUnit T ≫ ζ[A.tot] = 0 := by
    rw [AddMonObj.zero_eq_zero, AddMonObj.comp_zero]
  rw [h0, h0']
  set z := lift (0 : T ⟶ affineLineOver X) θ ≫ ModObj.smul (M := affineLineOver X) (X := A.tot)
  have hz : z + z = z := by
    have : z + z = lift (lift (0 : T ⟶ affineLineOver X) 0) θ ≫
        (σ[affineLineOver X] ▷ A.tot ≫ ModObj.smul (M := affineLineOver X) (X := A.tot)) := by
      rw [A.add_smul, Hom.add_def, ← Category.assoc, comp_lift]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, lift_fst, ← Category.assoc, comp_lift, lift_snd, lift_fst_assoc, lift_fst]
      · rw [lift_snd, lift_snd, ← Category.assoc, comp_lift, lift_snd, lift_fst_assoc, lift_snd]
    rw [this, ← Category.assoc, lift_whiskerRight, ← Hom.add_def, add_zero]
  exact add_eq_left.mp hz

/-- The coefficient scheme of `p` and `𝒢` is unique: two of them are isomorphic, and the isomorphism
keeps the forms.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsCoefficient.exists_iso (A B : HiggsCoefficient p 𝒢) :
    ∃ e : A.tot ≅ B.tot, ∀ (T : Over X) (θ : T ⟶ A.tot), B.form T (θ ≫ e.hom) = A.form T θ := by
  have key (A B : HiggsCoefficient p 𝒢) (T : Over X) (θ : T ⟶ A.tot) :
      B.form T (θ ≫ (B.form _).symm (A.form _ (𝟙 _))) = A.form T θ := by
    apply Subtype.ext
    rw [B.form_comp, Equiv.apply_symm_apply, ← A.form_comp, Category.comp_id]
  refine ⟨⟨(B.form _).symm (A.form _ (𝟙 _)), (A.form _).symm (B.form _ (𝟙 _)), ?_, ?_⟩, key A B⟩
  · exact (A.form _).injective ((key B A _ _).trans (Equiv.apply_symm_apply _ _))
  · exact (B.form _).injective ((key A B _ _).trans (Equiv.apply_symm_apply _ _))

/-- The zero field is the zero form.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsCoefficient.form_zero (T : Over X) : A.form T (toUnit T ≫ ζ[A.tot]) = 1 := by
  have h : toUnit T ≫ ζ[A.tot] = 0 := by rw [AddMonObj.zero_eq_zero, AddMonObj.comp_zero]
  have h1 := A.form_add (0 : T ⟶ A.tot) 0
  rw [h]
  rwa [add_zero, left_eq_mul] at h1

/-- Where `X → S` is a monomorphism there are no forms, and every Higgs field is zero.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsCoefficient.eq_zero_of_mono [Mono p] {T : Over X} (θ : T ⟶ A.tot) :
    θ = toUnit T ≫ ζ[A.tot] := by
  apply (A.form T).injective
  rw [HiggsCoefficient.form_zero]
  exact Subtype.ext (ComplementaryLemmas.HiggsForms.eq_one_of_mem_lieForms (A.form T θ).2)

end Stack

section Line

open ComplementaryLemmas ComplementaryLemmas.HiggsForms

/-- The coefficient scheme of the multiplicative group on the affine line exists: the Higgs fields
are the forms `f dx` for the functions `f`.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsCoefficient.exists_line (k : Type u) [CommRing k] :
    ∃ A : HiggsCoefficient (line k) (gmOver (line k)),
      ∀ (T : Over (Spec (.of (Polynomial k)))) (f : Γ(T.left, ⊤)), ∃! θ : T ⟶ A.tot,
        (A.form T θ).1 = gmForm (isCoordinate_line k) f := by
  refine ⟨gmCoefficient (isCoordinate_line k), fun T f => ?_⟩
  obtain ⟨θ, hθ⟩ := ((gmCoefficient (isCoordinate_line k)).form T).surjective
    ⟨_, gmForm_mem (isCoordinate_line k) f⟩
  exact ⟨θ, congrArg Subtype.val hθ, fun θ' h' =>
    ((gmCoefficient (isCoordinate_line k)).form T).injective ((Subtype.ext h').trans hθ.symm)⟩

/-- For the multiplicative group on the affine line there is a Higgs field that is not zero, the
form `dx`. So the zero bundle is not its coefficient scheme.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsCoefficient.exists_ne_zero (k : Type u) [CommRing k] [Nontrivial k]
    (A : HiggsCoefficient (line k) (gmOver (line k))) : ∃ θ : 𝟙_ _ ⟶ A.tot, θ ≠ ζ[A.tot] := by
  let x (b) : lieForms (line k) (gmOver (line k)) (𝟙_ _) := ⟨_, gmForm_mem (isCoordinate_line k) b⟩
  have h0 : x 0 = 1 := by
    have h := gmForm_add (isCoordinate_line k) (T := 𝟙_ _) 0 0
    rw [add_zero, left_eq_mul] at h
    exact Subtype.ext h
  refine ⟨(A.form _).symm (x 1), fun h => ?_⟩
  have h1 : x 1 = 1 := by
    have e : toUnit (𝟙_ _) ≫ ζ[A.tot] = ζ[A.tot] := by
      rw [toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp]
    rw [(Equiv.symm_apply_eq _).1 h, ← e, HiggsCoefficient.form_zero]
  have h2 := (bijective_gmForm (𝟙_ _) (isCoordinate_line k)).1 (h1.trans h0.symm)
  refine one_ne_zero (α := Polynomial k) ?_
  have h3 := congrArg (Scheme.ΓSpecIso (.of (Polynomial k))).hom h2
  rwa [map_one, map_zero] at h3

/-- On the affine line the forms determine the scalar action: a map of coefficient schemes that keeps
the forms keeps the products `λθ`.
Catalogue: rt-def-moduli-stack-higgs-bundles. -/
theorem HiggsCoefficient.scalar_smul_comp_of_form_eq {k : Type u} [CommRing k]
    {𝒢 T : Over (Spec (.of (Polynomial k)))} [GrpObj 𝒢] {A B : HiggsCoefficient (line k) 𝒢}
    (e : A.tot ⟶ B.tot) (he : ∀ {T} (θ : T ⟶ A.tot), B.form T (θ ≫ e) = A.form T θ)
    (l : T ⟶ affineLineOver (Spec (.of (Polynomial k)))) (θ : T ⟶ A.tot) :
    (lift l θ ≫ ModObj.smul (M := affineLineOver (Spec (.of (Polynomial k)))) (X := A.tot)) ≫ e =
      lift l (θ ≫ e) ≫
        ModObj.smul (M := affineLineOver (Spec (.of (Polynomial k)))) (X := B.tot) := by
  obtain ⟨m, hm⟩ := (isCoordinate_line k).exists_isScaling (functionEquiv T l)
  apply (B.form T).injective
  apply Subtype.ext
  rw [he, A.form_scalar l θ m hm, B.form_scalar l (θ ≫ e) m hm, he]

end Line

end HiggsHodgeSanity

end
