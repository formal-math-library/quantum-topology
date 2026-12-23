/-
The functions locally pulled back along a map of schemes, by their germs.
-/
import Canon.ClassicalLanglands.ConstantAlongFibres
import Canon.Lemmas.Topology.Sheaves.InverseImageStalk
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The germs of the functions constant along the fibres

A function on an open of `Z` is locally pulled back along `q : Z ⟶ S` exactly when its germ at each
point comes from a germ of `S` at the image.

## Main results

* `ClassicalLanglands.isPulledBack_iff_germ`: the criterion by germs.
* `ClassicalLanglands.isIso_mate_toPushforwardPulledBack`: the comparison with the inverse image of
  the functions of `S`.
* `ClassicalLanglands.isPulledBack_iff_of_section`: the global functions, for a map with a section.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ClassicalLanglands

variable {Z S : Scheme.{u}} (q : Z ⟶ S)

lemma germ_appLE {W : S.Opens} {V : Z.Opens} (h : V ≤ q ⁻¹ᵁ W) {z : Z} (hz : z ∈ V) (r : Γ(S, W)) :
    Z.presheaf.germ V z hz (q.appLE W V h r) = q.stalkMap z (S.presheaf.germ W (q z) (h hz) r) :=
  (Z.presheaf.germ_res_apply (homOfLE h) z hz (q.app W r)).trans
    (Scheme.Hom.germ_stalkMap_apply q W z (h hz) r).symm

/-- A function is locally pulled back exactly when its germs are. -/
theorem isPulledBack_iff_germ {V : Z.Opens} (f : Γ(Z, V)) :
    IsPulledBack q f ↔ ∀ (z : Z) (hz : z ∈ V),
      Z.presheaf.germ V z hz f ∈ Set.range (q.stalkMap z) := by
  refine forall₂_congr fun z hz => ⟨?_, ?_⟩
  · rintro ⟨W, V', hV, hW, hz', r, hr⟩
    refine ⟨S.presheaf.germ W (q z) (hW hz') r, ?_⟩
    rw [← germ_appLE q hW hz', ← hr]
    exact Z.presheaf.germ_res_apply (homOfLE hV) z hz' f
  · rintro ⟨s, hs⟩
    obtain ⟨W, hW, r, rfl⟩ := S.presheaf.exists_germ_eq s
    obtain ⟨V', hz', i, j, h⟩ := Z.presheaf.germ_eq z _ _ _ _
      ((Scheme.Hom.germ_stalkMap_apply q W z hW r).symm.trans hs)
    exact ⟨W, V', j.le, i.le, hz', r, h.symm⟩

/-- The stalk maps of a flat map are injective. -/
theorem stalkMap_injective_of_flat [Flat q] (z : Z) : Function.Injective (q.stalkMap z) := by
  algebraize [(q.stalkMap z).hom]
  have : Module.FaithfullyFlat (S.presheaf.stalk (q z)) (Z.presheaf.stalk z) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap q z) (q.toLRSHom.prop z)
  exact ‹RingHom.FaithfullyFlat _›.injective

/-- If the stalk maps of `q` are injective, as for flat `q`, the sheaf of the functions locally
pulled back is the inverse image `q⁻¹O_S`. -/
theorem isIso_mate_toPushforwardPulledBack (hq : ∀ z, Function.Injective (q.stalkMap z)) :
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} q.base).homEquiv
      S.ringCatSheaf (pulledBackSheaf q)).symm (toPushforwardPulledBack q)) := by
  refine TopCat.Sheaf.isIso_mate q.base (toPushforwardPulledBack q) fun z => ?_
  let P : TopCat.Presheaf RingCat.{u} Z := (pulledBackSheaf q).obj
  let O : TopCat.Presheaf RingCat.{u} S := S.ringCatSheaf.obj
  have hgerm (W : S.Opens) (hW : q z ∈ W) (r : Γ(S, W)) :
      ((TopCat.Presheaf.stalkFunctor RingCat.{u} (q z)).map (toPushforwardPulledBack q).hom ≫
        TopCat.Presheaf.stalkPushforward RingCat.{u} q.base P z) (O.germ W (q z) hW r) =
      P.germ (q ⁻¹ᵁ W) z hW ⟨q.app W r, app_mem_pulledBackSubring q W r⟩ :=
    ConcreteCategory.congr_hom
      ((TopCat.Presheaf.stalkFunctor_map_germ_assoc W (q z) hW (toPushforwardPulledBack q).hom
        _).trans (congrArg ((toPushforwardPulledBack q).hom.app (op W) ≫ ·)
          (TopCat.Presheaf.stalkPushforward_germ RingCat.{u} q.base P W z hW))) r
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro s t h
    obtain ⟨W, hW, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq O s
    obtain ⟨W', hW', r', rfl⟩ := TopCat.Presheaf.exists_germ_eq O t
    obtain ⟨V, hV, i, j, e⟩ := P.germ_eq z _ _ _ _
      ((hgerm W hW r).symm.trans (h.trans (hgerm W' hW' r')))
    have h₁ : S.presheaf.germ W (q z) hW r = S.presheaf.germ W' (q z) hW' r' := by
      refine hq z ((Scheme.Hom.germ_stalkMap_apply q W z hW r).trans (Eq.trans ?_
        (Scheme.Hom.germ_stalkMap_apply q W' z hW' r').symm))
      exact (Z.presheaf.germ_res_apply i z hV _).symm.trans
        ((congrArg (Z.presheaf.germ V z hV) (congrArg Subtype.val e)).trans
          (Z.presheaf.germ_res_apply j z hV _))
    obtain ⟨W₂, hW₂, i', j', e'⟩ := S.presheaf.germ_eq _ _ _ _ _ h₁
    exact (O.germ_res_apply i' (q z) hW₂ r).symm.trans ((congrArg (O.germ W₂ (q z) hW₂) e').trans
      (O.germ_res_apply j' (q z) hW₂ r'))
  · intro t
    obtain ⟨V, hV, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq P t
    obtain ⟨W, V', i, hW, hz, r, hr⟩ := f.2 z hV
    refine ⟨O.germ W (q z) (hW hz) r, (hgerm W (hW hz) r).trans ?_⟩
    exact (P.germ_res_apply (homOfLE hW) z hz _).symm.trans ((congrArg (P.germ V' z hz)
      (Subtype.ext hr.symm)).trans (P.germ_res_apply (homOfLE i) z hz f))

/-- On an integral scheme with a section over `S`, as on the product of `S` with a variety that has
a rational point, the global functions that are locally pulled back are the pullbacks of global
functions. -/
theorem isPulledBack_iff_of_section [IsIntegral Z] [Nonempty S] {σ : S ⟶ Z} (hσ : σ ≫ q = 𝟙 S)
    (f : Γ(Z, ⊤)) : IsPulledBack q f ↔ f ∈ Set.range q.appTop := by
  refine ⟨fun hf => ⟨σ.appTop f, ?_⟩, ?_⟩
  · obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨W, V, hV, hW, hz, r, hr⟩ := hf (σ s) trivial
    have hσ' (s : S) : q (σ s) = s :=
      (Scheme.Hom.comp_apply σ q s).symm.trans (congrArg (fun g : S ⟶ S => g s) hσ)
    let U : Z.Opens := V ⊓ q ⁻¹ᵁ (σ ⁻¹ᵁ V)
    have hU : Nonempty U := ⟨σ s, hz, show σ (q (σ s)) ∈ V from (hσ' s).symm ▸ hz⟩
    have hV' : σ ⁻¹ᵁ V ≤ W := fun t ht => hσ' t ▸ hW ht
    have hid (g : S ⟶ S) (hg : g = 𝟙 S) (h : σ ⁻¹ᵁ V ≤ g ⁻¹ᵁ W) :
        g.appLE W (σ ⁻¹ᵁ V) h = S.presheaf.map (homOfLE hV').op := by
      subst hg
      exact (congrArg (· ≫ S.presheaf.map (homOfLE h).op) (Scheme.Hom.id_app W)).trans
        (Category.id_comp _)
    have h₁ : S.presheaf.map (homOfLE le_top).op (σ.appTop f) =
        S.presheaf.map (homOfLE hV').op r :=
      calc S.presheaf.map (homOfLE le_top).op (σ.appTop f)
          = σ.appLE V (σ ⁻¹ᵁ V) le_rfl (Z.presheaf.map (homOfLE le_top).op f) :=
            ConcreteCategory.congr_hom (Scheme.Hom.map_appLE σ (U := V) (U' := ⊤)
              (V := σ ⁻¹ᵁ V) le_rfl (homOfLE le_top).op).symm f
        _ = (σ ≫ q).appLE W (σ ⁻¹ᵁ V) _ r := by
            rw [hr, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
        _ = S.presheaf.map (homOfLE hV').op r := by rw [hid _ hσ]
    refine map_injective_of_isIntegral Z (homOfLE (le_top : U ≤ ⊤)) ?_
    calc Z.presheaf.map (homOfLE le_top).op (q.appTop (σ.appTop f))
        = q.appLE (σ ⁻¹ᵁ V) U inf_le_right (S.presheaf.map (homOfLE le_top).op (σ.appTop f)) :=
          ConcreteCategory.congr_hom (Scheme.Hom.map_appLE q (U := σ ⁻¹ᵁ V) (U' := ⊤)
            (V := U) inf_le_right (homOfLE le_top).op).symm _
      _ = q.appLE W U (inf_le_left.trans hW) r := by
          rw [h₁, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      _ = Z.presheaf.map (homOfLE inf_le_left).op (q.appLE W V hW r) := by
          rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
      _ = Z.presheaf.map (homOfLE le_top).op f := by
          rw [← hr, ← CommRingCat.comp_apply, ← Functor.map_comp]
          rfl
  · rintro ⟨r, rfl⟩
    exact app_mem_pulledBackSubring q ⊤ r

end ClassicalLanglands
