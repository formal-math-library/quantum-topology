import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedPairing
import Canon.Lemmas.ClassicalLanglands.SquareRoot.LocallyBijective

/-!
# The associated bundle of a dual representation

An invariant bilinear form of representations `V'` and `V` gives a map from the associated bundle
of `V'` to the dual of that of `V`. It is an isomorphism when the form is perfect and the bundle
of `V` has local frames.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands.SquareRoot

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (hfix : ∀ (U : Y.Opens) (a : totalSections f π U),
    projMap (H := H) f π U a = actMap f π α hα U a → ∃! r : Γ(Y, U), toTotal f π U r = a)
variable {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

lemma equivariantRes_equivariantRes (W : FDComod.{u, u} k H) {U U' U'' : Y.Opens} (h : U' ≤ U)
    (h' : U'' ≤ U') (s : equivariantSections f π α hα W U) :
    equivariantRes f π α hα W h' (equivariantRes f π α hα W h s) =
      equivariantRes f π α hα W (h'.trans h) s :=
  (ConcreteCategory.congr_hom
    ((equivariantPresheaf f π α hα W).map_comp (homOfLE h).op (homOfLE h').op) s).symm

/-- An equivariant section of `V'` over `U` as a functional on the bundle of `V`. -/
def pairingFunctional (U : Y.Opens) (s' : equivariantSections f π α hα V' U) :
    Scheme.Modules.functionals (associatedBundle f π α hα V) U :=
  ⟨fun W => sectionPairing f π α hα B hB hfix W.1 (equivariantRes f π α hα V' W.2 s'),
    fun _ W' hW h s => (res_sectionPairing f π α hα B hB hfix h _ s).trans <|
      congrArg (fun x => sectionPairing f π α hα B hB hfix W' x (equivariantRes f π α hα V h s))
        (equivariantRes_equivariantRes f π α hα V' hW h s')⟩

/-- The map from the bundle of `V'` to the dual of the bundle of `V`. -/
def toDual : associatedBundle f π α hα V' ⟶
    Scheme.Modules.dual (associatedBundle f π α hα V) :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (associatedBundle f π α hα V').val.obj U)
      (Y := (Scheme.Modules.dual (associatedBundle f π α hα V)).val.obj U)
      { toFun := fun s' => pairingFunctional f π α hα hfix B hB U.unop s'
        map_add' := fun s t => Subtype.ext <| funext fun W => by
          refine (congrArg (sectionPairing f π α hα B hB hfix W.1)
            ((equivariantRes f π α hα V' W.2).map_add
              (show equivariantSections f π α hα V' U.unop from s)
              (show equivariantSections f π α hα V' U.unop from t))).trans
            ((sectionPairing f π α hα B hB hfix W.1).map_add _ _)
        map_smul' := fun r s => Subtype.ext <| funext fun W => LinearMap.ext fun x => by
          refine (LinearMap.congr_fun ((congrArg (sectionPairing f π α hα B hB hfix W.1)
            ((associatedBundle f π α hα V').val.map_smul (homOfLE W.2).op r s)).trans
              (LinearMap.map_smul _ _ _)) x).trans ?_
          rfl }
     naturality := fun {U U'} i => ModuleCat.hom_ext <| LinearMap.ext fun s' =>
      Subtype.ext <| funext fun W => congrArg (sectionPairing f π α hα B hB hfix W.1)
        (equivariantRes_equivariantRes f π α hα V' i.unop.le W.2 s') }⟩

lemma toDual_app_apply {U : Y.Opens} (s' : equivariantSections f π α hα V' U)
    (W : {W : Y.Opens // W ≤ U}) :
    ((toDual f π α hα hfix B hB).app U s' :
      Scheme.Modules.functionals (associatedBundle f π α hα V) U).1 W =
      sectionPairing f π α hα B hB hfix W.1 (equivariantRes f π α hα V' W.2 s') :=
  rfl

variable (hframe : ∀ y : Y, ∃ (U : Y.Opens)
  (e : Fin (Module.finrank k V) → equivariantSections f π α hα V U),
    y ∈ U ∧ Submodule.span (totalSections f π U) (Set.range fun i => (e i).1) = ⊤)

include hframe in
/-- For a perfect form and a bundle with local frames the bundle of `V'` is the dual. -/
theorem isIso_toDual (hperf : Function.Bijective B) : IsIso (toDual f π α hα hfix B hB) := by
  refine Scheme.Modules.isIso_of_locally_bijective _ fun y => ?_
  obtain ⟨U, e, hy, he⟩ := hframe y
  refine ⟨U, hy, fun U' hU' => ?_⟩
  have hbij : ∀ W ≤ U', Function.Bijective (sectionPairing f π α hα B hB hfix W) := fun W hW =>
    bijective_sectionPairing f π α hα B hB hfix
      (span_equivariantRes f π α hα he (hW.trans hU')) hperf
  have hid : ∀ x : equivariantSections f π α hα V' U', equivariantRes f π α hα V' le_rfl x = x :=
    fun x => ConcreteCategory.congr_hom ((equivariantPresheaf f π α hα V').map_id (op U')) x
  refine ⟨fun s t h => ?_, fun φ => ?_⟩
  · refine (hbij U' le_rfl).1 ?_
    have h' : sectionPairing f π α hα B hB hfix U' (equivariantRes f π α hα V' le_rfl s) =
        sectionPairing f π α hα B hB hfix U' (equivariantRes f π α hα V' le_rfl t) :=
      congrFun (congrArg Subtype.val h) ⟨U', le_rfl⟩
    exact ((congrArg _ (hid s)).symm.trans h').trans (congrArg _ (hid t))
  · obtain ⟨s, hs⟩ := (hbij U' le_rfl).2
      ((φ : Scheme.Modules.functionals (associatedBundle f π α hα V) U').1 ⟨U', le_rfl⟩)
    refine ⟨s, Subtype.ext <| funext fun W => ?_⟩
    -- two functionals that agree on the frame restricted to `W` are equal
    obtain ⟨b, hb⟩ := exists_basis_of_frame f π α hα hfix
      (span_equivariantRes f π α hα he (W.2.trans hU'))
    refine b.ext fun i => ?_
    have hφ := (φ : Scheme.Modules.functionals (associatedBundle f π α hα V) U').2 U' W.1 le_rfl
      W.2 (equivariantRes f π α hα V hU' (e i))
    have hbi : b i = equivariantRes f π α hα V W.2 (equivariantRes f π α hα V hU' (e i)) :=
      (congrFun hb i).trans (equivariantRes_equivariantRes f π α hα V hU' W.2 (e i)).symm
    rw [hbi]
    exact (res_sectionPairing f π α hα B hB hfix W.2 s _).symm.trans
      ((congrArg (Y.presheaf.map (homOfLE W.2).op).hom
        (LinearMap.congr_fun hs (equivariantRes f π α hα V hU' (e i)))).trans hφ)

end ClassicalLanglands.SquareRoot
