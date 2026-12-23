import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationHoCat
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.IsoNerveComplete
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Lemmas.HigherCat.ToInvSpace

/-!
# The classification diagram of a category is complete

An invertible arrow of a simplicial space comes with two triangles whose middle face lies in the
component of a degenerate arrow.  In a classification diagram the components are isomorphism
classes of arrows, so an invertible arrow is an isomorphism of the category.

## Main results

* `CobordismProgram.HalfDualizableTarget.exists_triangles_of_isInvertible`
* `CobordismProgram.HalfDualizableTarget.isCompleteSegalSpace_classification`
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

namespace CobordismProgram.HalfDualizableTarget

variable {X : SimplicialObject SSet.{u}}

/-- The arrow under a point of a space of arrows. -/
theorem fst_app_yonedaEquiv_lift {A B K : SSet.{u}} {f : A ⟶ K} {g : B ⟶ K} {a : A _⦋0⦌}
    {b : Δ[0] ⟶ B} (w : SSet.const a ≫ f = b ≫ g) :
    (hoPullback.fst f g).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift w)) = a := by
  refine (SSet.yonedaEquiv_comp (hoPullback.lift w) (hoPullback.fst f g)).symm.trans ?_
  rw [hoPullback.lift_fst, SSet.yonedaEquiv_const]

/-- An invertible arrow is, up to paths, the first side of a triangle and the second side of a
triangle whose middle sides are degenerate. -/
theorem exists_triangles_of_isInvertible {e : (X _⦋1⦌) _⦋0⦌} (h : IsInvertible X e) :
    (∃ w : (X _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((X.δ 2).app (op ⦋0⦌) w) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((X.δ 1).app (op ⦋0⦌) w) =
        SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) (edgeSource X e))) ∧
    ∃ w : (X _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((X.δ 0).app (op ⦋0⦌) w) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((X.δ 1).app (op ⦋0⦌) w) =
        SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) (edgeTarget X e)) := by
  obtain ⟨⟨g, t, ht₁, -, ht₃⟩, ⟨g', t', -, ht₂', ht₃'⟩⟩ := h
  have face : ∀ {x y x' y' z' : (X _⦋0⦌) _⦋0⦌} (m : compSpace X x' y' z' ⟶ mapSpace X x y)
      (d : X _⦋2⦌ ⟶ X _⦋1⦌) (_ : m ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ d)
      (s : (compSpace X x' y' z') _⦋0⦌) (p : (mapSpace X x y) _⦋0⦌),
      SSet.π₀.mk (m.app (op ⦋0⦌) s) = SSet.π₀.mk p →
      SSet.π₀.mk (d.app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) s)) =
        SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) p) := by
    intro x y x' y' z' m d hm s p hp
    have := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) hp
    exact (congrArg (fun φ : compSpace X x' y' z' ⟶ X _⦋1⦌ => SSet.π₀.mk (φ.app (op ⦋0⦌) s))
      hm).symm.trans (((SSet.mapπ₀_mk _ _).symm.trans this).trans (SSet.mapπ₀_mk _ _))
  constructor
  · refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) t, ?_, ?_⟩
    · exact (face (compSpace.first X _ _ _) (X.δ 2) (hoPullback.map_fst ..) t _ ht₁).trans
        (congrArg SSet.π₀.mk (fst_app_yonedaEquiv_lift (mapSpace.ofEdge_comm X e)))
    · exact (face (compSpace.composite X _ _ _) (X.δ 1) (hoPullback.map_fst ..) t _ ht₃).trans
        (congrArg SSet.π₀.mk (fst_app_yonedaEquiv_lift (mapSpace.idPoint_comm X _)))
  · refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) t', ?_, ?_⟩
    · exact (face (compSpace.second X _ _ _) (X.δ 0) (hoPullback.map_fst ..) t' _ ht₂').trans
        (congrArg SSet.π₀.mk (fst_app_yonedaEquiv_lift (mapSpace.ofEdge_comm X e)))
    · exact (face (compSpace.composite X _ _ _) (X.δ 1) (hoPullback.map_fst ..) t' _ ht₃').trans
        (congrArg SSet.π₀.mk (fst_app_yonedaEquiv_lift (mapSpace.idPoint_comm X _)))

variable {G : Type u} [Groupoid.{v} G]

/-- Vertices of the nerve of a groupoid in one component are joined by an arrow. -/
theorem nonempty_hom_of_π₀_eq {u v : (nerve G) _⦋0⦌} (h : SSet.π₀.mk u = SSet.π₀.mk v) :
    Nonempty (u.obj 0 ⟶ v.obj 0) := by
  have := kanComplex_nerve_of_groupoid G
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (nerve G) h
  exact ⟨eqToHom (congrArg (fun s => s.obj 0) e.src_eq.symm) ≫
    (show ComposableArrows G 1 from e.edge).map' 0 1 ≫
    eqToHom (congrArg (fun s => s.obj 0) e.tgt_eq)⟩

variable (C : Type u) [Category.{v} C]

/-- An invertible arrow of the classification diagram is an isomorphism, and conversely. -/
theorem isInvertible_classification_iff (s : ((isoNerve C) _⦋1⦌) _⦋0⦌) :
    IsInvertible (isoNerve C) s ↔ isoChain C (s.obj 0) := by
  have congr : ∀ {e e' : Core (Fin 2 ⥤ C)}, (e ⟶ e') →
      ∀ P : ∀ {a b : C}, (a ⟶ b) → Prop,
      (∀ {a b a' b' : C} (i : a ≅ a') (j : b ≅ b') (f : a ⟶ b), P f → P (i.inv ≫ f ≫ j.hom)) →
      P (ComposableArrows.hom e.of) → P (ComposableArrows.hom e'.of) := by
    intro e e' γ P hP he
    have nat := γ.iso.hom.naturality (homOfLE (Fin.zero_le (1 : Fin 2)))
    have := hP (γ.iso.app 0) (γ.iso.app 1) _ he
    simp only [Iso.app_inv, Iso.app_hom] at this
    erw [nat, Iso.inv_hom_id_app_assoc] at this
    exact this
  constructor
  · intro h
    obtain ⟨⟨w, h₂, h₁⟩, ⟨w', h₀, h₁'⟩⟩ := exists_triangles_of_isInvertible h
    obtain ⟨α⟩ := nonempty_hom_of_π₀_eq (G := Core (Fin 2 ⥤ C)) h₂
    obtain ⟨α'⟩ := nonempty_hom_of_π₀_eq (G := Core (Fin 2 ⥤ C)) h₁.symm
    obtain ⟨β⟩ := nonempty_hom_of_π₀_eq (G := Core (Fin 2 ⥤ C)) h₀
    obtain ⟨β'⟩ := nonempty_hom_of_π₀_eq (G := Core (Fin 2 ⥤ C)) h₁'.symm
    let W : Fin 3 ⥤ C :=
      ((show ComposableArrows (Core (Fin 3 ⥤ C)) 0 from w).obj 0).of
    let W' : Fin 3 ⥤ C :=
      ((show ComposableArrows (Core (Fin 3 ⥤ C)) 0 from w').obj 0).of
    have i₁ : IsIso (W.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) :=
      congr α' (fun f => IsIso f) (fun i j f hf => by infer_instance)
        (isoChain_degenerateChain_obj C _)
    have i₂ : IsIso (W'.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) :=
      congr β' (fun f => IsIso f) (fun i j f hf => by infer_instance)
        (isoChain_degenerateChain_obj C _)
    have m₁ : IsSplitMono (W.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) := by
      refine IsSplitMono.mk' ⟨W.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) ≫
        inv (W.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))), ?_⟩
      rw [← Category.assoc, ← W.map_comp, homOfLE_comp, IsIso.hom_inv_id]
    have m₂ : IsSplitEpi (W'.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) := by
      refine IsSplitEpi.mk' ⟨inv (W'.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) ≫
        W'.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)), ?_⟩
      rw [Category.assoc, ← W'.map_comp, homOfLE_comp, IsIso.inv_hom_id]
    have k₁ := congr α (fun f => IsSplitMono f) (fun i j f hf => by infer_instance) m₁
    have k₂ := congr β (fun f => IsSplitEpi f) (fun i j f hf => by infer_instance) m₂
    have : IsSplitMono (ComposableArrows.hom (s.obj 0).of) := k₁
    have : IsSplitEpi (ComposableArrows.hom (s.obj 0).of) := k₂
    exact isIso_of_mono_of_isSplitEpi _
  · intro h
    have hk : ∀ m : ℕ, SSet.KanComplex ((isoNerve C) _⦋m⦌) := fun m =>
      kanComplex_isoNerve_obj C (op ⦋m⦌)
    let x : Core (Fin 1 ⥤ C) := Core.mk (ComposableArrows.mk₀ ((s.obj 0).of.obj 0))
    have hd := isInvertible_degenerate (isoNerve C) (nerveEquiv.symm x)
    refine (isInvertible_congr_of_π₀_mk_eq hk ?_).1 hd
    let ε : ((degenerateChain C).obj x).of ≅ (s.obj 0).of :=
      ComposableArrows.isoMk₁ (Iso.refl _)
        (@asIso _ _ _ _ (ComposableArrows.hom (s.obj 0).of) h) rfl
    exact SSet.π₀.sound (SSet.Edge.mk
      (show (nerve (Core (Fin 2 ⥤ C))) _⦋1⦌ from
        ComposableArrows.mk₁ (show (degenerateChain C).obj x ⟶ s.obj 0 from ⟨ε⟩))
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))

/-- **The classification diagram of a category is a complete Segal space.** -/
theorem isCompleteSegalSpace_classification : IsCompleteSegalSpace (isoNerve C) := by
  obtain ⟨τ, hτ, hτι⟩ := exists_isIso_lift_nerveMap_ι (isoChain C) (invSpace (isoNerve C))
    (fun n t => forall_congr' fun i => isInvertible_classification_iff C _)
  let ψ : (isoNerve C) _⦋0⦌ ⟶ nerve (isoChain C).FullSubcategory :=
    nerveMap ((isoChain C).lift (degenerateChain C) (isoChain_degenerateChain_obj C))
  exact .of_comp_ι (isSegalSpace_classification C) (φ := ψ ≫ τ)
    ((Category.assoc ψ τ _).trans (congrArg (ψ ≫ ·) hτι))
    ((isWeakEquivalence_nerveMap_lift_degenerateChain C).comp (isWeakEquivalence_of_isIso τ))

end CobordismProgram.HalfDualizableTarget
