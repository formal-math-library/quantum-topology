/-
Disoriented cobordisms are the classes of smooth disoriented surfaces.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.CommonEnd
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.HasType
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Types

/-!
# Disoriented cobordisms and smooth surfaces

## Main result

* `ClarkMorrisonWalker.DisorientedCobordism.exists_equiv_smoothCobordism`: the disoriented
  cobordisms are the compact smooth dotted disoriented surfaces up to homeomorphism relative to the
  boundary, composed by gluing.
-/

namespace ClarkMorrisonWalker.DisorientedCobordism

/-- **Disoriented cobordisms are classes of surfaces.**  The morphisms from `S` to `T` are in
bijection with the compact smooth dotted disoriented surfaces from `S` to `T`, up to homeomorphism
relative to the boundary.  Any two classes with a common end have surfaces that can be glued along
this end, and the composite is the class of the surface glued. -/
theorem exists_equiv_smoothCobordism :
    (∀ S T : DisorientedSmoothing,
      Equivalence (@SmoothCobordism.Homeomorphic S T)) ∧
    ∃ e : ∀ S T : DisorientedSmoothing,
        Quot (@SmoothCobordism.Homeomorphic S T) ≃ DisorientedCobordism S T,
      (∀ (S T) (M : SmoothCobordism S T) (Y : DisorientedSurface S T), M.HasType Y →
        e S T (Quot.mk _ M) = mk Y) ∧
      (∀ (S T U) (M : SmoothCobordism S T) (M' : SmoothCobordism T U) (N : SmoothCobordism S U),
        Nonempty (M.Gluing M' N) →
          e S U (Quot.mk _ N) = (e S T (Quot.mk _ M)).comp (e T U (Quot.mk _ M'))) ∧
      ∀ (S T U) (f : DisorientedCobordism S T) (g : DisorientedCobordism T U),
        ∃ (M : SmoothCobordism S T) (M' : SmoothCobordism T U) (N : SmoothCobordism S U),
          e S T (Quot.mk _ M) = f ∧ e T U (Quot.mk _ M') = g ∧ Nonempty (M.Gluing M' N) := by
  choose Y hY using fun S T (M : SmoothCobordism S T) =>
    (DisorientedSurface.smoothCobordism_classification S T).1 M
  choose R hR using fun S T (Y : DisorientedSurface S T) =>
    (DisorientedSurface.smoothCobordism_classification S T).2.1 Y
  have hiff : ∀ {S T} {M M' : SmoothCobordism S T} {Z Z' : DisorientedSurface S T}, M.HasType Z →
      M'.HasType Z' → (M.Homeomorphic M' ↔ mk Z = mk Z') := fun h h' =>
    ((DisorientedSurface.smoothCobordism_classification _ _).2.2 _ _ _ _ h h').trans
      (Quotient.eq (r := surfaceSetoid _ _)).symm
  have heq : ∀ {S T} (M M' : SmoothCobordism S T),
      M.Homeomorphic M' ↔ mk (Y S T M) = mk (Y S T M') := fun M M' => hiff (hY _ _ M) (hY _ _ M')
  let f (S T) : Quot (SmoothCobordism.Homeomorphic (S := S) (T := T)) → DisorientedCobordism S T :=
    Quot.lift (fun M => mk (Y S T M)) fun M M' h => (heq M M').1 h
  have hf : ∀ S T, Function.Bijective (f S T) := fun S T => by
    constructor
    · rintro ⟨M⟩ ⟨M'⟩ h
      exact Quot.sound ((heq M M').2 h)
    · rintro ⟨Z⟩
      exact ⟨Quot.mk _ (R S T Z), (hiff (hY S T _) (hR S T Z)).1
        ((hiff (hR S T Z) (hR S T Z)).2 rfl)⟩
  have hfY : ∀ S T (M : SmoothCobordism S T) Z, M.HasType Z → f S T (Quot.mk _ M) = mk Z :=
    fun S T M Z h => (hiff (hY S T M) h).1 ((hiff h h).2 rfl)
  refine ⟨fun S T => ⟨fun M => (heq M M).2 rfl, fun h => (heq _ _).2 ((heq _ _).1 h).symm,
    fun h h' => (heq _ _).2 (((heq _ _).1 h).trans ((heq _ _).1 h'))⟩,
    fun S T => Equiv.ofBijective (f S T) (hf S T), hfY, ?_, ?_⟩
  · rintro S T U M M' N ⟨G⟩
    exact hfY S U N _ (SmoothCobordism.HasType.comp (hY S T M) (hY T U M') G)
  · rintro S T U ⟨Z⟩ ⟨Z'⟩
    obtain ⟨M, M', N, h, h', hN⟩ := SmoothCobordism.exists_gluing (R S T Z) (R T U Z')
    exact ⟨M, M', N, hfY _ _ _ _ (h _ (hR S T Z)), hfY _ _ _ _ (h' _ (hR T U Z')), hN⟩

end ClarkMorrisonWalker.DisorientedCobordism
