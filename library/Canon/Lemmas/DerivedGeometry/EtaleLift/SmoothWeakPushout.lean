import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.EtaleLift.PushTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.ReducedPoints.JointPointSpace
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.Cells.ExtensionFibration
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.InfinityCat.CoherentSliceArrows

/-!
# Weak pushouts of smooth maps over dg algebras

A smooth map of semifree dg algebras is a cell extension that is flat and smooth on `H₀`, followed
by an invertible map.  Its cobase change along a second cell extension is again smooth and gives a
weak coproduct in the slice under the source.  So in the homotopy category of a left fibration
over dg algebras an arrow over a smooth map has a weak pushout along every arrow, and the leg
opposite to it is smooth.

## Main results

* `DerivedGeometry.isSmooth_toAnimated_morphismEdge_iff`: smooth edges of maps.
* `DerivedGeometry.exists_weakCoproduct_smooth`: the model in the slice.
* `DerivedGeometry.exists_weakPushout_smooth`: the weak pushout.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat CoherentNerve CommDGAlgCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (Edge edgeClass leftFibrations)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An arrow before an isomorphism is read off their composite. -/
theorem eq_id_comp_inv_of_comp_eq {D : Type*} [Category D] {a b b' : D} {f : a ⟶ b'} {t : b' ⟶ b}
    {g : a ⟶ b} [IsIso t] (h : f ≫ t = g) : f = 𝟙 a ≫ g ≫ inv t := by
  simp [← h]

/-- An arrow is read off a square of isomorphisms. -/
theorem eq_inv_comp_of_square {D : Type*} [Category D] {a a' b c d v : D} {σ : a ⟶ b} {t : b ⟶ c}
    {σ₃ : a' ⟶ d} {i : a ⟶ a'} {g : b ⟶ d} {j : c ⟶ v} {σ' : a' ⟶ v} [IsIso σ] [IsIso t]
    [IsIso σ₃] (h₃ : i ≫ σ₃ = σ ≫ g) (hj : (σ ≫ t) ≫ j = i ≫ σ') :
    j = inv t ≫ g ≫ inv σ₃ ≫ σ' := by
  rw [← cancel_epi (σ ≫ t), hj, Category.assoc, IsIso.hom_inv_id_assoc, ← reassoc_of% h₃,
    IsIso.hom_inv_id_assoc]

/-- The edge of a map is smooth exactly when the map is flat and smooth on `H₀`. -/
theorem isSmooth_toAnimated_morphismEdge_iff {X Y : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ Y.1) :
    animatedAlgebras.IsSmooth ((toAnimated k).app (op ⦋1⦌) (morphismEdge (homOfMap φ)).edge) ↔
      IsFlatMap φ ∧ (mapZeroHomology φ).toRingHom.Smooth := by
  have h := isSmooth_toAnimated_iff ((algebraEdge φ).edge : (DGAlgebra k).obj (op ⦋1⦌))
  rw [simplexMap_algebraEdge φ] at h
  exact h.trans (and_congr_right fun _ => CommDGAlgCat.smooth_homologyZeroMap_iff φ)

/-- Edges of dg algebras with isomorphic classes are smooth together. -/
theorem isSmooth_toAnimated_of_iso {a b a' b' : (DGAlgebra k) _⦋0⦌} {e : Edge a b}
    {e' : Edge a' b'} (l : SSet.hoObj a' ⟶ SSet.hoObj a) (r : SSet.hoObj b ⟶ SSet.hoObj b')
    [hl : IsIso l] [hr : IsIso r] (h : edgeClass e' = l ≫ edgeClass e ≫ r)
    (he : animatedAlgebras.IsSmooth ((toAnimated k).app _ e.edge)) :
    animatedAlgebras.IsSmooth ((toAnimated k).app _ e'.edge) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨i, rfl⟩ := TwoCells.exists_homMk_eq l
  obtain ⟨j, rfl⟩ := TwoCells.exists_homMk_eq r
  refine animatedAlgebras.IsSmooth.of_homMk_eq (e := e.map (toAnimated k))
    (e' := e'.map (toAnimated k)) (((isInvertibleEdge_iff_isIso_class i).2 hl).map (toAnimated k))
    (((isInvertibleEdge_iff_isIso_class j).2 hr).map (toAnimated k)) ?_ he
  exact (congrArg (imageClass (toAnimated k)) h).trans ((imageClass_comp _ _ _).trans
    (congrArg (imageClass (toAnimated k) (edgeClass i) ≫ ·) (imageClass_comp _ _ _)))

/-- An edge that becomes isomorphic to a smooth one after an isomorphism is smooth. -/
theorem isSmooth_toAnimated_of_comp_eq {a b b' : (DGAlgebra k) _⦋0⦌} {e : Edge a b}
    {e' : Edge a b'} (t : SSet.hoObj b' ⟶ SSet.hoObj b) (ht : IsIso t)
    (h : edgeClass e' ≫ t = edgeClass e)
    (he : animatedAlgebras.IsSmooth ((toAnimated k).app _ e.edge)) :
    animatedAlgebras.IsSmooth ((toAnimated k).app _ e'.edge) := by
  exact isSmooth_toAnimated_of_iso (𝟙 _) (inv t)
    (@eq_id_comp_inv_of_comp_eq _ _ _ _ _ _ _ _ ht h) he

/-- An edge opposite to a smooth one in a square of isomorphisms is smooth. -/
theorem isSmooth_toAnimated_of_square {a a' b c d v : (DGAlgebra k) _⦋0⦌} {g : Edge b d}
    {j : Edge c v} (σ : SSet.hoObj a ⟶ SSet.hoObj b) (t : SSet.hoObj b ⟶ SSet.hoObj c)
    (σ₃ : SSet.hoObj a' ⟶ SSet.hoObj d) (σ' : SSet.hoObj a' ⟶ SSet.hoObj v) (hσ : IsIso σ)
    (ht : IsIso t) (hσ₃ : IsIso σ₃) (hσ' : IsIso σ') (i : SSet.hoObj a ⟶ SSet.hoObj a')
    (h₃ : i ≫ σ₃ = σ ≫ edgeClass g) (hj : (σ ≫ t) ≫ edgeClass j = i ≫ σ')
    (hg : animatedAlgebras.IsSmooth ((toAnimated k).app _ g.edge)) :
    animatedAlgebras.IsSmooth ((toAnimated k).app _ j.edge) := by
  exact isSmooth_toAnimated_of_iso (inv t) (inv σ₃ ≫ σ') 
    (@eq_inv_comp_of_square _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσ ht hσ₃ h₃ hj) hg

/-- In a factorisation of a smooth map by a cell extension and an invertible map the extension is
flat and smooth on `H₀`. -/
theorem isFlatMap_and_smooth_incl {X X₁ : (semifreeAlgebras k).Obj} {φ : X.1 ⟶ X₁.1}
    (hs : animatedAlgebras.IsSmooth ((toAnimated k).app _ (morphismEdge (homOfMap φ)).edge))
    (E : CellExtension X.1) (q : E.semifreeTotal.1 ⟶ X₁.1) (hq : E.incl ≫ q = φ)
    (hb : IsHomologyBijective q) :
    IsFlatMap E.incl ∧ (mapZeroHomology E.incl).toRingHom.Smooth := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  let A : (semifreeAlgebras k).Obj := E.semifreeTotal
  let g : X ⟶ A := homOfMap E.incl
  let t : A ⟶ X₁ := homOfMap q
  have ht : IsIso (classOfHom t) :=
    (isInvertibleEdge_iff_isIso_class _).1 (hb.isInvertibleEdge (X := A))
  have hc : classOfHom g ≫ classOfHom t = classOfHom (homOfMap φ) :=
    (classOfHom_comp g t).trans (congrArg classOfHom
      ((homOfMap_comp _ _).symm.trans (congrArg homOfMap hq)))
  have h : animatedAlgebras.IsSmooth ((toAnimated k).app _ (edgeOfHom X A g).edge) :=
    isSmooth_toAnimated_of_comp_eq (e := edgeOfHom X X₁ (homOfMap φ)) (e' := edgeOfHom X A g)
      (classOfHom t) ht hc hs
  exact (isSmooth_toAnimated_morphismEdge_iff (X := X) (Y := A) E.incl).1 h

/-- **The cobase change of a smooth map is a weak coproduct in the slice, with a smooth leg.** -/
theorem exists_weakCoproduct_smooth {s s₁ s₂ : (DGAlgebra k) _⦋0⦌} (e₁ : Edge s s₁)
    (e₂ : Edge s s₂) (hs : animatedAlgebras.IsSmooth ((toAnimated k).app _ e₁.edge)) :
    ∃ (U : SSet.{u + 1}) (r : U ⟶ DGAlgebra k) (ι₀ u₁ u₂ m : U _⦋0⦌)
      (i₁ : SSet.hoObj u₁ ⟶ SSet.hoObj m) (i₂ : SSet.hoObj u₂ ⟶ SSet.hoObj m)
      (k₁ : SSet.hoObj ι₀ ⟶ SSet.hoObj u₁) (k₂ : SSet.hoObj ι₀ ⟶ SSet.hoObj u₂)
      (σ₁ : SSet.hoObj (r.app _ u₁) ⟶ SSet.hoObj s₁) (σ₂ : SSet.hoObj (r.app _ u₂) ⟶ SSet.hoObj s₂)
      (h₀ : r.app _ ι₀ = s),
      SSet.Quasicategory U ∧ leftFibrations r ∧ IsStronglyInitial ι₀ ∧ IsIso σ₁ ∧ IsIso σ₂ ∧
      (∀ (w : U _⦋0⦌) (p₁ : SSet.hoObj u₁ ⟶ SSet.hoObj w) (p₂ : SSet.hoObj u₂ ⟶ SSet.hoObj w),
        ∃ t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂) ∧
      imageClass r k₁ ≫ σ₁ = eqToHom (congrArg SSet.hoObj h₀) ≫ edgeClass e₁ ∧
      imageClass r k₂ ≫ σ₂ = eqToHom (congrArg SSet.hoObj h₀) ≫ edgeClass e₂ ∧
      ∀ (v : (DGAlgebra k) _⦋0⦌) (j : Edge s₂ v) (σ₃ : SSet.hoObj (r.app _ m) ⟶ SSet.hoObj v),
        IsIso σ₃ → σ₂ ≫ edgeClass j = imageClass r i₂ ≫ σ₃ →
          animatedAlgebras.IsSmooth ((toAnimated k).app _ j.edge) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : ∀ R S : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom R S) := fun R S =>
    kanComplex_mapsUnderForms S.1 R.2
  obtain ⟨X, rfl⟩ := exists_vertexOf_eq s
  obtain ⟨X₁, rfl⟩ := exists_vertexOf_eq s₁
  obtain ⟨X₂, rfl⟩ := exists_vertexOf_eq s₂
  obtain ⟨ψ₁, rfl⟩ := exists_edgeOfHom_eq e₁
  obtain ⟨ψ₂, rfl⟩ := exists_edgeOfHom_eq e₂
  obtain ⟨φ₁, rfl⟩ := exists_homOfMap_eq ψ₁
  obtain ⟨φ₂, rfl⟩ := exists_homOfMap_eq ψ₂
  obtain ⟨E₁, q₁, hq₁, -, hb₁, -⟩ := CellExtension.exists_semifree_factorization φ₁
  obtain ⟨E₂, q₂, hq₂, -, hb₂, -⟩ := CellExtension.exists_semifree_factorization φ₂
  let A₁ : (semifreeAlgebras k).Obj := E₁.semifreeTotal
  let A₂ : (semifreeAlgebras k).Obj := E₂.semifreeTotal
  let M : (semifreeAlgebras k).Obj := CellExtension.semifreeTotal (B := A₂) (E₁.push E₂.incl)
  let f₁ : X ⟶ A₁ := homOfMap E₁.incl
  let f₂ : X ⟶ A₂ := homOfMap E₂.incl
  let g₁ : A₁ ⟶ M := homOfMap (E₁.pushHom E₂.incl)
  let g₂ : A₂ ⟶ M := homOfMap (X := A₂) (Y := M) (E₁.push E₂.incl).incl
  let t₁ : A₁ ⟶ X₁ := homOfMap q₁
  let t₂ : A₂ ⟶ X₂ := homOfMap q₂
  have ht₁ : IsIso (classOfHom t₁) :=
    (isInvertibleEdge_iff_isIso_class _).1 (hb₁.isInvertibleEdge (X := A₁))
  have ht₂ : IsIso (classOfHom t₂) :=
    (isInvertibleEdge_iff_isIso_class _).1 (hb₂.isInvertibleEdge (X := A₂))
  have hfg : f₁ ≫ g₁ = f₂ ≫ g₂ := (homOfMap_comp _ _).symm.trans
    ((congrArg homOfMap (E₁.incl_pushHom E₂.incl)).trans (homOfMap_comp _ _))
  have hfib : ∀ (E : CellExtension X.1) (y : (semifreeAlgebras k).Obj),
      Fibration (sPrecomp (homOfMap (X := X) (Y := E.semifreeTotal) E.incl) y) := fun E y => by
    rw [sPrecomp_homOfMap]
    exact E.fibration_mapsPrecomp_incl
      (fun n hn a ha => (Submodule.eq_bot_iff _).1 (X.2.deg_eq_bot n hn) a ha) y.1
  have : ∀ y, Fibration (sPrecomp f₁ y) := hfib E₁
  have : ∀ y, Fibration (sPrecomp f₂ y) := hfib E₂
  obtain ⟨U, r, ι₀, u₁, u₂, m, i₁, i₂, k₁, k₂, σ₁, σ₂, σ₃, h₀, hU, hr, hι₀, hσ₁, hσ₂, hσ₃, hw,
      h₁, h₂, h₃⟩ := exists_weakCoproduct_of_square f₁ f₂ g₁ g₂ hfg fun W γ₁ γ₂ h => by
    obtain ⟨G₁, rfl⟩ := exists_homOfMap_eq γ₁
    obtain ⟨G₂, rfl⟩ := exists_homOfMap_eq γ₂
    rw [← homOfMap_comp, ← homOfMap_comp] at h
    have hG : E₁.incl ≫ G₁ = E₂.incl ≫ G₂ := (underlyingAlgMap_homOfMap (X := X) (Y := W) _).symm.trans
      ((congrArg underlyingAlgMap h).trans (underlyingAlgMap_homOfMap _))
    exact ⟨homOfMap (X := M) (E₁.pushDesc E₂.incl G₂ G₁ hG),
      (homOfMap_comp _ _).symm.trans (congrArg homOfMap (E₁.pushHom_pushDesc _ _ _ hG)),
      (homOfMap_comp _ _).symm.trans (congrArg homOfMap (E₁.incl_pushDesc _ _ _ hG))⟩
  have hc₁ : classOfHom f₁ ≫ classOfHom t₁ = classOfHom (homOfMap φ₁) :=
    (classOfHom_comp f₁ t₁).trans (congrArg classOfHom
      ((homOfMap_comp _ _).symm.trans (congrArg homOfMap hq₁)))
  have hc₂ : classOfHom f₂ ≫ classOfHom t₂ = classOfHom (homOfMap φ₂) :=
    (classOfHom_comp f₂ t₂).trans (congrArg classOfHom
      ((homOfMap_comp _ _).symm.trans (congrArg homOfMap hq₂)))
  refine ⟨U, r, ι₀, u₁, u₂, m, i₁, i₂, k₁, k₂, σ₁ ≫ classOfHom t₁, σ₂ ≫ classOfHom t₂, h₀, hU, hr,
    hι₀, @IsIso.comp_isIso _ _ _ _ _ _ _ hσ₁ ht₁, @IsIso.comp_isIso _ _ _ _ _ _ _ hσ₂ ht₂, hw,
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hc₁)),
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hc₂)), fun v j σ hσ hj => ?_⟩
  obtain ⟨hflat, hsm⟩ := isFlatMap_and_smooth_incl hs E₁ q₁ hq₁ hb₁
  exact isSmooth_toAnimated_of_square (g := morphismEdge g₂) (j := j) σ₂ (classOfHom t₂) σ₃ σ hσ₂
    ht₂ hσ₃ hσ (imageClass r i₂) h₃ hj
    ((isSmooth_toAnimated_morphismEdge_iff (X := A₂) (Y := M) (E₁.push E₂.incl).incl).2
      (E₁.isFlatMap_and_smooth_push E₂.incl X.2 A₂.2 hflat hsm))

/-- **An arrow over a smooth map has a weak pushout along every arrow, with a smooth leg.** -/
theorem exists_weakPushout_smooth {P : SSet.{u + 1}} {q : P ⟶ DGAlgebra k}
    (hq : leftFibrations q) [SSet.Quasicategory P] {x x' c : P _⦋0⦌} (f : Edge x x') (a : Edge x c)
    (hf : animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ f.edge))) :
    ∃ (d : P _⦋0⦌) (i : SSet.hoObj x' ⟶ SSet.hoObj d) (j : Edge c d),
      edgeClass f ≫ i = edgeClass a ≫ edgeClass j ∧
      (∀ (w : P _⦋0⦌) (p : SSet.hoObj x' ⟶ SSet.hoObj w) (p' : SSet.hoObj c ⟶ SSet.hoObj w),
        edgeClass f ≫ p = edgeClass a ≫ p' → ∃ t, i ≫ t = p ∧ edgeClass j ≫ t = p') ∧
      animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ j.edge)) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  obtain ⟨U, r, ι₀, u₁, u₂, m, i₁, i₂, k₁, k₂, σ₁, σ₂, h₀, _, hr, hι₀, hσ₁, hσ₂, hw, h₁, h₂, hsm⟩ :=
    exists_weakCoproduct_smooth (f.map q) (a.map q) hf
  obtain ⟨Q, ρ, _, hρ, ι, hι, rfl⟩ : ∃ (Q : SSet.{u + 1}) (ρ : Q ⟶ P) (_ : SSet.Quasicategory Q),
      leftFibrations ρ ∧ ∃ ι : Q _⦋0⦌, IsStronglyInitial ι ∧ ρ.app _ ι = x := by
    obtain ⟨ι, hι, hx⟩ := exists_slice_vertex x
    exact ⟨_, _, inferInstance, altSlice.leftFibrations_forget _, ι, hι, hx⟩
  obtain ⟨d, i, j, hij, hup, σ₃, hσ₃, hj⟩ := exists_weakPushout_of_slice (hi₁ := hσ₁) (hi₂ := hσ₂)
    hq hρ hι hr hι₀ h₀ i₁ i₂ hw k₁ k₂ (edgeClass f) (edgeClass a) σ₁ σ₂
    (h₁.trans (congrArg _ (imageClass_edgeClass q f).symm))
    (h₂.trans (congrArg _ (imageClass_edgeClass q a).symm))
  obtain ⟨j, rfl⟩ := TwoCells.exists_homMk_eq j
  exact ⟨d, i, j, hij, hup, hsm _ (j.map q) σ₃ hσ₃ hj⟩

end DerivedGeometry

end
