import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert

universe u v w

namespace CategoryTheory.PresheafOfGroups

open Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}}

/-- A torsor under `𝒢` is locally trivial: every object `X` has a covering sieve `S` such that
over each `f : Y ⟶ X` in `S` there is a section `q` of the torsor for which left translation
`g ↦ g • q` is a bijection from `𝒢` onto the torsor at every `Z ⟶ Y`.
Catalogue: nt-def-g-torsor. -/
theorem SheafTorsor.locallyTrivial (P : PresheafOfGroups.SheafTorsor J 𝒢) (X : C) :
    ∃ S ∈ J X, ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S f → ∃ q : P.obj.obj (op Y), ∀ ⦃Z : C⦄ (h : Z ⟶ Y),
      Function.Bijective fun g : 𝒢.obj (op Z) => g • P.obj.map h.op q := by
  refine ⟨_, P.locallyNonempty X, ?_⟩
  rintro Y f ⟨W, a, b, ⟨q⟩, rfl⟩
  refine ⟨P.obj.map a.op q, fun Z h => ⟨fun g₁ g₂ hg => ?_, fun x => ?_⟩⟩
  · simp only at hg
    have hfix : (g₂⁻¹ * g₁) • P.obj.map h.op (P.obj.map a.op q) =
        P.obj.map h.op (P.obj.map a.op q) := by
      rw [mul_smul, hg, inv_smul_smul]
    exact (inv_mul_eq_one.mp (P.eq_one_of_smul_eq _ _ hfix)).symm
  · have := P.isPretransitive (op Z)
    exact MulAction.exists_smul_eq (𝒢.obj (op Z)) _ x

/-- For `𝒢` a `J`-sheaf of groups and `Q` a `J`-sheaf of sets with a left action of `𝒢`
compatible with restriction, the torsor axioms (simple transitivity on each `Q(U)` and local
nonemptiness) hold if and only if `Q` is locally trivial: every object has a covering sieve over
whose members some section `q` makes left translation `g ↦ g • q` a bijection from `𝒢`.
Catalogue: nt-def-g-torsor. -/
theorem SheafTorsor.fields_iff_locallyTrivial
    (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) (Q : Cᵒᵖ ⥤ Type w)
    (hQ : Presheaf.IsSheaf J Q) [∀ U, MulAction (𝒢.obj U) (Q.obj U)]
    (map_smul : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (g : 𝒢.obj U) (q : Q.obj U),
      Q.map f (g • q) = (𝒢.map f).hom g • Q.map f q) :
    ((∀ U : Cᵒᵖ, MulAction.IsPretransitive (𝒢.obj U) (Q.obj U)) ∧
      (∀ {U : Cᵒᵖ} (g : 𝒢.obj U) (q : Q.obj U), g • q = q → g = 1) ∧
      ∀ X : C, Sieve.generate (fun Y _ => Nonempty (Q.obj (op Y))) ∈ J X) ↔
    ∀ X : C, ∃ S ∈ J X, ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S f → ∃ q : Q.obj (op Y),
      ∀ ⦃Z : C⦄ (h : Z ⟶ Y), Function.Bijective fun g : 𝒢.obj (op Z) => g • Q.map h.op q := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact SheafTorsor.locallyTrivial
      { obj := Q, isSheaf := hQ, map_smul := map_smul, isPretransitive := h₁,
        eq_one_of_smul_eq := h₂, locallyNonempty := h₃ }
  · intro hloc
    have hQs := (isSheaf_iff_isSheaf_of_type J Q).1 hQ
    have h𝒢s := (isSheaf_iff_isSheaf_of_type J _).1 h𝒢
    have hfree : ∀ {X : C} (g : 𝒢.obj (op X)) (q : Q.obj (op X)), g • q = q → g = 1 := by
      intro X g q hgq
      obtain ⟨S, hS, hS'⟩ := hloc X
      refine (h𝒢s S hS).isSeparatedFor.ext fun Y f hf => ?_
      obtain ⟨q₀, hq₀⟩ := hS' hf
      obtain ⟨a, ha⟩ := (hq₀ (𝟙 Y)).2 (Q.map f.op q)
      show (𝒢.map f.op).hom g = (𝒢.map f.op).hom 1
      rw [map_one]
      have hfix : ((𝒢.map f.op).hom g * a) • Q.map (𝟙 Y).op q₀ = a • Q.map (𝟙 Y).op q₀ := by
        simp only at ha
        rw [mul_smul, ha, ← map_smul, hgq]
      exact mul_eq_right.mp ((hq₀ (𝟙 Y)).1 hfix)
    have huniq : ∀ {X : C} (g₁ g₂ : 𝒢.obj (op X)) (x y : Q.obj (op X)),
        g₁ • x = y → g₂ • x = y → g₁ = g₂ := by
      intro X g₁ g₂ x y h₁ h₂
      have hfix : (g₂⁻¹ * g₁) • x = x := by rw [mul_smul, h₁, ← h₂, inv_smul_smul]
      exact (inv_mul_eq_one.mp (hfree _ _ hfix)).symm
    have hex : ∀ {Y : C} (q₀ : Q.obj (op Y)),
        (∀ ⦃Z : C⦄ (h : Z ⟶ Y), Function.Bijective fun g : 𝒢.obj (op Z) => g • Q.map h.op q₀) →
        ∀ x y : Q.obj (op Y), ∃ g : 𝒢.obj (op Y), g • x = y := by
      intro Y q₀ hq₀ x y
      obtain ⟨a, ha⟩ := (hq₀ (𝟙 Y)).2 x
      obtain ⟨b, hb⟩ := (hq₀ (𝟙 Y)).2 y
      simp only at ha hb
      exact ⟨b * a⁻¹, by rw [mul_smul, ← ha, inv_smul_smul, hb]⟩
    have htrans : ∀ (X : C) (q₁ q₂ : Q.obj (op X)), ∃ g : 𝒢.obj (op X), g • q₁ = q₂ := by
      intro X q₁ q₂
      obtain ⟨S, hS, hS'⟩ := hloc X
      have hx : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S f →
          ∃ g : 𝒢.obj (op Y), g • Q.map f.op q₁ = Q.map f.op q₂ := by
        intro Y f hf
        obtain ⟨q₀, hq₀⟩ := hS' hf
        exact hex q₀ hq₀ _ _
      choose k hk using hx
      let x : Presieve.FamilyOfElements (𝒢 ⋙ forget GrpCat) S.arrows := fun _ _ hf => k hf
      have hxc : x.Compatible := by
        rw [Presieve.compatible_iff_sieveCompatible]
        intro Y Z f e hf
        refine huniq _ _ (Q.map (e ≫ f).op q₁) (Q.map (e ≫ f).op q₂)
          (hk (S.downward_closed hf e)) ?_
        show (𝒢.map e.op).hom (k hf) • Q.map (e ≫ f).op q₁ = Q.map (e ≫ f).op q₂
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← map_smul, hk hf]
      obtain ⟨t, ht, -⟩ := h𝒢s S hS x hxc
      refine ⟨t, (hQs S hS).isSeparatedFor.ext fun Y f hf => ?_⟩
      have e : (𝒢.map f.op).hom t = k hf := ht f hf
      rw [map_smul, e, hk hf]
    have hne : ∀ X : C, Sieve.generate (fun Y _ => Nonempty (Q.obj (op Y))) ∈ J X := by
      intro X
      obtain ⟨S, hS, hS'⟩ := hloc X
      refine J.superset_covering (fun Y f hf => ?_) hS
      obtain ⟨q, -⟩ := hS' hf
      exact ⟨Y, 𝟙 Y, f, ⟨q⟩, Category.id_comp f⟩
    exact ⟨fun U => ⟨fun q₁ q₂ => htrans U.unop q₁ q₂⟩, fun g q h => hfree g q h, hne⟩

/-- The converse constructor: for `𝒢` a `J`-sheaf of groups, a `J`-sheaf of sets `Q` with a left
action of `𝒢` compatible with restriction that is locally left translation is a torsor under `𝒢`.
Catalogue: nt-def-g-torsor. -/
def SheafTorsor.ofLocallyTrivial
    (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) (Q : Cᵒᵖ ⥤ Type w)
    (hQ : Presheaf.IsSheaf J Q) [∀ U, MulAction (𝒢.obj U) (Q.obj U)]
    (map_smul : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (g : 𝒢.obj U) (q : Q.obj U),
      Q.map f (g • q) = (𝒢.map f).hom g • Q.map f q)
    (hloc : ∀ X : C, ∃ S ∈ J X, ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S f → ∃ q : Q.obj (op Y),
      ∀ ⦃Z : C⦄ (h : Z ⟶ Y), Function.Bijective fun g : 𝒢.obj (op Z) => g • Q.map h.op q) :
    PresheafOfGroups.SheafTorsor J 𝒢 :=
  { obj := Q, isSheaf := hQ, map_smul := map_smul,
    isPretransitive := ((SheafTorsor.fields_iff_locallyTrivial h𝒢 Q hQ map_smul).2 hloc).1,
    eq_one_of_smul_eq := ((SheafTorsor.fields_iff_locallyTrivial h𝒢 Q hQ map_smul).2 hloc).2.1,
    locallyNonempty := ((SheafTorsor.fields_iff_locallyTrivial h𝒢 Q hQ map_smul).2 hloc).2.2 }

end CategoryTheory.PresheafOfGroups
