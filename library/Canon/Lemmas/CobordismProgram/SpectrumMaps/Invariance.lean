import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Invariance of spaces of maps of spectra under level equivalences of the source

A map of spectra is a monomorphism into the product of its target with the cone on its source,
followed by the projection, and the projection has a section; both are weak equivalences at every
level.  So restriction along every level equivalence of sources is a weak equivalence of the
spaces of maps into a spectrum with Kan levels.

## Main definitions

* `CobordismProgram.SpectrumCone.obj E`: the cone on a spectrum, levelwise contractible.
* `CobordismProgram.SpectrumCone.incl E`: the inclusion of a spectrum in its cone.
* `CobordismProgram.SpectrumCone.prod E W`: the levelwise product of two spectra.

## Main statements

* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_restriction`: invariance.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram.SpectrumCone

open CoherentSpectrumMap

variable (E : SSet.Spectrum.{u})

/-- The pairs of a simplex and a time that are collapsed in the cone: over the base point or at
the time `0`. -/
def Collapsed (n : ℕ) (k : SimplexCategoryᵒᵖ) (p : (E.X n ⊗ Δ[1] : SSet.{u}).obj k) : Prop :=
  p.1 = baseAt E n k ∨ p.2 = intervalEnd 0 k

/-- Collapsing the collapsed pairs to one. -/
def Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) (a b : (E.X n ⊗ Δ[1] : SSet.{u}).obj k) : Prop :=
  Collapsed E n k a ∧ Collapsed E n k b

/-- Collapsed pairs are natural. -/
theorem Collapsed.map {n : ℕ} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    {p : (E.X n ⊗ Δ[1] : SSet.{u}).obj k} (h : Collapsed E n k p) :
    Collapsed E n l ((E.X n ⊗ Δ[1] : SSet.{u}).map θ p) :=
  h.imp (fun e => (congrArg ((E.X n).map θ) e).trans
      (NatTrans.naturality_apply (E.base n) θ PUnit.unit).symm)
    fun e => (congrArg ((Δ[1] : SSet.{u}).map θ) e).trans (intervalEnd_map 0 θ)

/-- The level of the cone. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel E n k)
  map θ := ↾Quot.map ((E.X n ⊗ Δ[1] : SSet.{u}).map θ)
    fun _ _ h => ⟨Collapsed.map E θ h.1, Collapsed.map E θ h.2⟩
  map_id k := by
    ext ⟨p⟩
    exact congrArg (Quot.mk _) (ConcreteCategory.congr_hom ((E.X n ⊗ Δ[1]).map_id k) p)
  map_comp θ θ' := by
    ext ⟨p⟩
    exact congrArg (Quot.mk _) (ConcreteCategory.congr_hom ((E.X n ⊗ Δ[1]).map_comp θ θ') p)

/-- Two pairs are equal in the cone only when both are collapsed or they are equal. -/
theorem eq_or_collapsed {n : ℕ} {k : SimplexCategoryᵒᵖ}
    {a b : (E.X n ⊗ Δ[1] : SSet.{u}).obj k} (h : Quot.mk (Rel E n k) a = Quot.mk _ b) :
    a = b ∨ Rel E n k a b := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact Or.inr h
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with rfl | ih
    · exact ih'
    rcases ih' with rfl | ih'
    · exact Or.inr ih
    exact Or.inr ⟨ih.1, ih'.2⟩

/-- The cone on a spectrum: at every level the quotient of the cylinder by its end `0` and the
line over the base point, the suspension acting on the spectrum. -/
noncomputable def obj : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (level E)
  (fun n =>
    { app := fun k => ↾fun _ => (Quot.mk _ (baseAt E n k, intervalEnd 0 k) : (level E n).obj k)
      naturality := fun k l θ => by
        ext
        exact Quot.sound ⟨Or.inr rfl, Collapsed.map E θ (Or.inr rfl)⟩ })
  (fun n =>
    { app := fun k => ↾fun p => Quot.lift
        (fun q : (E.X n ⊗ Δ[1] : SSet.{u}).obj k =>
          (Quot.mk _ ((E.σ n).app k (q.1, p.2), q.2) : (level E (n + 1)).obj k))
        (fun a b h => Quot.sound
          ⟨h.1.imp (fun e => (congrArg (fun x => (E.σ n).app k (x, p.2)) e).trans
              (σ_base_apply E n k p.2)) id,
            h.2.imp (fun e => (congrArg (fun x => (E.σ n).app k (x, p.2)) e).trans
              (σ_base_apply E n k p.2)) id⟩) p.1
      naturality := fun k l θ => by
        ext ⟨⟨⟨x, t⟩⟩, e⟩
        exact congrArg (fun y => Quot.mk _ (y, (Δ[1] : SSet.{u}).map θ t))
          (NatTrans.naturality_apply (E.σ n) θ ((x, e) : (E.X n ⊗ Δ[1] : SSet.{u}).obj k)) })
  (fun n => by
    ext k ⟨_, e⟩
    exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩)
  (fun n => by
    ext k ⟨⟨⟨x, t⟩⟩, ⟨e, he⟩⟩
    exact Quot.sound ⟨Or.inl (σ_boundary_apply E n k x he), Or.inr rfl⟩)

/-- The inclusion of a spectrum at the time `1` of its cone. -/
noncomputable def incl : E ⟶ obj E :=
  SSet.Spectrum.Hom.mk
  (fun n =>
    { app := fun k => ↾fun x => (Quot.mk _ (x, intervalEnd 1 k) : (level E n).obj k)
      naturality := fun k l θ => rfl })
  (fun n => by
    ext k
    exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩)
  (fun n => by
    ext k ⟨x, e⟩
    rfl)

/-- The inclusion in the cone is injective. -/
theorem incl_injective (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective (((incl E).app n).app k) := fun x y h => by
  rcases eq_or_collapsed E h with h | ⟨h₁, h₂⟩
  · exact congrArg Prod.fst h
  · rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact h₁.trans h₂.symm
      · exact absurd (intervalEnd_injective h₂) (by decide)
    · exact absurd (intervalEnd_injective h₁) (by decide)

/-- The minimum with the end `0` on the left is the end `0`. -/
theorem intervalMin_zero_left (k : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj k) :
    intervalMin.app k (intervalEnd 0 k, e) = intervalEnd 0 k := by
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => ?_)))
  exact min_eq_left (Fin.zero_le _)

/-- The minimum is natural. -/
theorem intervalMin_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (t e : (Δ[1] : SSet.{u}).obj k) :
    intervalMin.app l ((Δ[1] : SSet.{u}).map θ t, (Δ[1] : SSet.{u}).map θ e) =
      (Δ[1] : SSet.{u}).map θ (intervalMin.app k (t, e)) :=
  rfl

/-- The image of a pair under the contraction at the time `p`. -/
noncomputable def contractAt (n : ℕ) (k : SimplexCategoryᵒᵖ) (p : (Δ[1] : SSet.{u}).obj k)
    (q : (E.X n).obj k × (Δ[1] : SSet.{u}).obj k) : Quot (Rel E n k) :=
  Quot.mk (Rel E n k) (q.1, intervalMin.app k (q.2, p))

/-- The contraction respects the collapse. -/
theorem contractAt_eq (n : ℕ) (k : SimplexCategoryᵒᵖ) (p : (Δ[1] : SSet.{u}).obj k)
    (a b : (E.X n).obj k × (Δ[1] : SSet.{u}).obj k) (h : Rel E n k a b) :
    contractAt E n k p a = contractAt E n k p b :=
  Quot.sound
    ⟨h.1.imp id fun e => (congrArg (fun t => intervalMin.app k (t, p)) e).trans
        (intervalMin_zero_left k p),
      h.2.imp id fun e => (congrArg (fun t => intervalMin.app k (t, p)) e).trans
        (intervalMin_zero_left k p)⟩

/-- The contraction of a level of the cone onto its base point. -/
noncomputable def contraction (n : ℕ) : level E n ⊗ Δ[1] ⟶ level E n where
  app k := ↾fun p : Quot (Rel E n k) × (Δ[1] : SSet.{u}).obj k =>
    Quot.lift (contractAt E n k p.2) (contractAt_eq E n k p.2) p.1
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    change Quot.lift (contractAt E n l ((Δ[1] : SSet.{u}).map θ p.2)) (contractAt_eq E n l _)
      ((level E n).map θ p.1) =
      (level E n).map θ (Quot.lift (contractAt E n k p.2) (contractAt_eq E n k p.2) p.1)
    obtain ⟨q, e⟩ := p
    induction q using Quot.ind with
    | mk a =>
      exact congrArg (fun y => Quot.mk (Rel E n l) ((E.X n).map θ a.1, y))
        (intervalMin_map θ a.2 e)

variable {E}

/-- The levelwise product of two spectra. -/
noncomputable def prod (E W : SSet.Spectrum.{u}) : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (fun n => E.X n ⊗ W.X n) (fun n => lift (E.base n) (W.base n))
  (fun n => lift ((fst _ _ ▷ Δ[1]) ≫ E.σ n) ((snd _ _ ▷ Δ[1]) ≫ W.σ n))
  (fun n => by
    apply CartesianMonoidalCategory.hom_ext
    · ext k ⟨_, e⟩
      exact σ_base_apply E n k e
    · ext k ⟨_, e⟩
      exact σ_base_apply W n k e)
  (fun n => by
    apply CartesianMonoidalCategory.hom_ext
    · ext k ⟨⟨x, y⟩, ⟨e, he⟩⟩
      exact σ_boundary_apply E n k x he
    · ext k ⟨⟨x, y⟩, ⟨e, he⟩⟩
      exact σ_boundary_apply W n k y he)

/-- The projection of the product. -/
noncomputable def prodFst (E W : SSet.Spectrum.{u}) : prod E W ⟶ E :=
  SSet.Spectrum.Hom.mk (fun _ => fst _ _) (fun _ => lift_fst _ _) fun _ => lift_fst _ _

/-- The section of the projection at the base point. -/
noncomputable def prodInl (E W : SSet.Spectrum.{u}) : E ⟶ prod E W :=
  SSet.Spectrum.Hom.mk (fun n => lift (𝟙 _) (toUnit _ ≫ W.base n))
  (fun n => by
    ext k
    rfl)
  (fun n => by
    ext k ⟨x, e⟩
    exact Prod.ext rfl (σ_base_apply W n k e).symm)

/-- The graph of a map, with values in the product with the cone. -/
noncomputable def graph {E' : SSet.Spectrum.{u}} (g : E ⟶ E') : E ⟶ prod E' (obj E) :=
  SSet.Spectrum.Hom.mk (fun n => lift (g.app n) ((incl E).app n))
  (fun n => by
    ext k
    exact Prod.ext (hom_base_apply g n k) (hom_base_apply (incl E) n k))
  (fun n => by
    ext k ⟨x, e⟩
    exact Prod.ext (hom_σ_apply g n k x e) (hom_σ_apply (incl E) n k x e))

/-- A product with a weakly contractible simplicial set projects by a weak equivalence. -/
theorem isWeakEquivalence_fst {A B : SSet.{u}} (b : 𝟙_ SSet.{u} ⟶ B)
    (h : B ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ h = toUnit B ≫ b) (h₁ : SSet.ι₁ ≫ h = 𝟙 B) :
    IsWeakEquivalence (fst A B) := by
  refine isWeakEquivalence_of_homotopyInverse _ (lift (𝟙 A) (toUnit A ≫ b)) ?_
    (congrArg HomotopyClass.mk (lift_fst _ _))
  refine HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds ((α_ A B Δ[1]).hom ≫ A ◁ h) ?_ ?_)
  · apply CartesianMonoidalCategory.hom_ext
    · ext k ⟨a, x⟩
      rfl
    · ext k ⟨a, x⟩
      exact congrArg (fun f => f.app k x) h₀
  · apply CartesianMonoidalCategory.hom_ext
    · ext k ⟨a, x⟩
      rfl
    · ext k ⟨a, x⟩
      exact congrArg (fun f => f.app k x) h₁

/-- The projection of the product with a cone is a level equivalence. -/
theorem isWeakEquivalence_prodFst (E' E : SSet.Spectrum.{u}) (n : ℕ) :
    IsWeakEquivalence ((prodFst E' (obj E)).app n) := by
  refine isWeakEquivalence_fst ((obj E).base n) (contraction E n) ?_ ?_
  · ext k ⟨⟨x, t⟩⟩
    exact Quot.sound ⟨Or.inr (congrArg (fun f => f.app k t) lift_id_const_zero_intervalMin),
      Or.inr rfl⟩
  · ext k ⟨⟨x, t⟩⟩
    exact congrArg (fun y => Quot.mk _ (x, y))
      (congrArg (fun f => f.app k t) lift_id_const_one_intervalMin)

end CobordismProgram.SpectrumCone

namespace CobordismProgram.coherentMapsSpace

open SpectrumCone

/-- **Restriction along a level equivalence of the sources is a weak equivalence**, the target
having Kan levels. -/
theorem isWeakEquivalence_restriction {E E' : SSet.Spectrum.{u}} (g : E ⟶ E')
    (hg : ∀ n, IsWeakEquivalence (g.app n)) {F : SSet.Spectrum.{u}}
    (hF : ∀ n, SSet.KanComplex (F.X n)) : IsWeakEquivalence (restriction g F) := by
  have hmono : ∀ n, Mono ((graph g).app n) := fun n =>
    (NatTrans.mono_iff_mono_app _).2 fun k => (mono_iff_injective _).2 fun x y h =>
      incl_injective E n k (congrArg Prod.snd h :)
  have hgr : ∀ n, IsWeakEquivalence ((graph g).app n) := fun n => by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_prodFst E' E n) ?_
    have h : (graph g).app n ≫ (prodFst E' (obj E)).app n = g.app n := lift_fst _ _
    rw [h]
    exact hg n
  have hinl : ∀ n, IsWeakEquivalence ((prodInl E' (obj E)).app n) := fun n => by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_prodFst E' E n) ?_
    have h : (prodInl E' (obj E)).app n ≫ (prodFst E' (obj E)).app n = 𝟙 _ := lift_fst _ _
    rw [h]
    exact isWeakEquivalence_id _
  have hinl' : ∀ n, Mono ((prodInl E' (obj E)).app n) := fun n =>
    SplitMono.mono ⟨(prodFst E' (obj E)).app n, lift_fst _ _⟩
  have hp : IsWeakEquivalence (restriction (prodFst E' (obj E)) F) := by
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_restriction_of_mono _ hinl' hF hinl) ?_
    rw [← restriction_comp]
    have h : prodInl E' (obj E) ≫ prodFst E' (obj E) = 𝟙 E' :=
      SSet.Spectrum.Hom.ext (funext fun n => lift_fst _ _)
    rw [h, restriction_id]
    exact isWeakEquivalence_id _
  have hcomp : g = graph g ≫ prodFst E' (obj E) :=
    SSet.Spectrum.Hom.ext (funext fun n => (lift_fst _ _).symm)
  rw [hcomp, restriction_comp]
  exact hp.comp (isWeakEquivalence_restriction_of_mono _ hmono hF hgr)

end CobordismProgram.coherentMapsSpace
