import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Extended
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Sanity
import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Minimal

/-!
# Tests for the geometric fixed points over a universe
-/

noncomputable section

namespace ComplementaryLemmas.UniverseFixedPointsSanity

universe u w

open CategoryTheory OrthogonalSpectrum CoordinateFree

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (𝒰 : GUniverse G U) (H : Subgroup G)

/-- The subrepresentation zero. -/
def zeroPart : FreePart 𝒰 H :=
  ⟨⟨⊥, inferInstance, fun g v hv => by
      rw [(Submodule.mem_bot ℝ).1 hv, map_zero]
      exact zero_mem _⟩,
    fun _ hv _ => (Submodule.mem_bot ℝ).1 hv⟩

theorem isMin_zeroPart : IsMin (zeroPart 𝒰 H) := fun _ _ => bot_le (α := Submodule ℝ U)

instance : Subsingleton ((freePartRep 𝒰 H).obj (zeroPart 𝒰 H)).V :=
  inferInstanceAs (Subsingleton (⊥ : Submodule ℝ U))

/-- The orthogonal `G`-spectrum `X(- ⊕ V)`. -/
abbrev shifted (V : Action EuclideanSpaceCat.{u} G) (X : GSpectrum.{u} G) : GSpectrum.{u} G :=
  (Action.res _ ((MonoidHom.id G).prod (MonoidHom.id G))).obj
    (((actionBifunctor spectrumShift).obj V).obj X)

/-- The spectrum `X` as `X(- ⊕ V)` for `V = 0`. -/
def zeroShifted (V : Action EuclideanSpaceCat.{u} G) [Subsingleton V.V] (X : GSpectrum.{u} G) :
    X ⟶ shifted V X where
  hom := zeroShift V.V X.V
  comm g := (zeroShift_comp (X.ρ g) (V.ρ g)).symm

theorem injective_of_isIso {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) [IsIso f] (n : ℕ) :
    Function.Injective (f.f n) :=
  Function.LeftInverse.injective (g := (inv f).f n) fun x =>
    congrArg (fun g => MatrixGroupSpectrum.Hom.f g n x) (IsIso.hom_inv_id f)

variable [H.Normal]

/-- The diagram of the spectra `X(- ⊕ V)^H`. -/
abbrev fixedDiagram (X : GSpectrum.{u} G) : FreePart 𝒰 H ⥤ OrthogonalSpectrum.{u} :=
  (freePartRep 𝒰 H ⋙ actionBifunctor spectrumShift ⋙ (Functor.whiskeringRight _ _ _).obj
    (Action.res _ ((MonoidHom.id G).prod (MonoidHom.id G)) ⋙ residualFixedPoints H)).flip.obj X ⋙
      Action.forget _ _

/-- The map from the fixed points to the geometric fixed points. -/
def fromFixedPoints (X : GSpectrum.{u} G) :
    (fixedPoints H).obj X ⟶ ((geometricFixedPoints 𝒰 H).obj X).V :=
  (fixedPoints H).map (zeroShifted ((freePartRep 𝒰 H).obj (zeroPart 𝒰 H)) X) ≫
    spectrumHocolim.inclusion (fixedDiagram 𝒰 H X) (zeroPart 𝒰 H)

/-- The geometric fixed points contain the fixed points. -/
theorem injective_fromFixedPoints (X : GSpectrum.{u} G) (n : ℕ) :
    Function.Injective ((fromFixedPoints 𝒰 H X).f n) := by
  refine (spectrumHocolim.inclusion_injective (D := fixedDiagram 𝒰 H X)
    (isMin_zeroPart 𝒰 H) n).comp fun x y h => Subtype.ext ?_
  exact injective_of_isIso (zeroShift ((freePartRep 𝒰 H).obj (zeroPart 𝒰 H)).V X.V) n
    (congrArg Subtype.val h)

instance subsingleton_freePart_bot : Subsingleton (FreePart 𝒰 ⊥) := by
  have h (V : FreePart 𝒰 ⊥) : V.1.1 = ⊥ := eq_bot_iff.2 fun v hv =>
    (Submodule.mem_bot ℝ).2 (V.2 v hv fun g hg => by
      rw [(Subgroup.mem_bot).1 hg, map_one]
      rfl)
  exact ⟨fun V W => Subtype.ext (Subtype.ext ((h V).trans (h W).symm))⟩

/-- The geometric fixed points under the trivial group are the fixed points under it. -/
theorem isIso_fromFixedPoints_bot (X : GSpectrum.{u} G) : IsIso (fromFixedPoints 𝒰 ⊥ X) := by
  have : IsIso (zeroShifted ((freePartRep 𝒰 ⊥).obj (zeroPart 𝒰 ⊥)) X).hom :=
    isIso_zeroShift _
  have : IsIso (zeroShifted ((freePartRep 𝒰 ⊥).obj (zeroPart 𝒰 ⊥)) X) :=
    Action.isIso_of_hom_isIso _
  exact IsIso.comp_isIso' inferInstance
    (spectrumHocolim.isIso_inclusion (D := fixedDiagram 𝒰 ⊥ X) (zeroPart 𝒰 ⊥))

section Free

variable {G : Type u}

open GeometricFixedPointsSanity

/-- The label in `G`, if any, of a point of `X(V)` for the spectrum `X` with levels `G` and a base
point. -/
def label (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (optionSpectrum G).spaceAt V → Option G :=
  Quot.lift (fun p => p.1.elim (fun _ => p.2) fun _ => none) <| by
    have h {p : ({v : Fin (Module.finrank ℝ V) → V // Orthonormal ℝ v} ⊕ Unit) × Option G}
        (hp : p.1 = .inr () ∨ p.2 = none) : (p.1.elim (fun _ => p.2) fun _ => none) = none := by
      obtain ⟨p | p, x⟩ := p
      · exact hp.resolve_left Sum.inl_ne_inr
      · rfl
    rintro _ _ (⟨p, q, hp, hq⟩ | ⟨v, w, A, x, h⟩)
    · exact (h hp).trans (h hq).symm
    · rfl

theorem eq_base_of_label {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q : (optionSpectrum G).spaceAt V} (h : label V q = none) :
    q = (optionSpectrum G).spaceAtBase V := by
  obtain ⟨⟨v | v, x⟩, rfl⟩ := Quot.exists_rep q
  · exact Quot.sound (.collapse _ _ (.inr h) (.inl rfl))
  · exact Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl))

theorem label_map {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : V →ₗᵢ[ℝ] V) (q : (optionSpectrum G).spaceAt V) :
    label V (spaceAtMap _ φ 0 q) = label V q := by
  let b : ComplementFrame φ 0 :=
    { b := Fin.elim0, orthonormal := ⟨fun i => i.elim0, fun i => i.elim0⟩
      inner_eq_zero := fun _ i => i.elim0, finrank_add := rfl }
  have hb : b.vec 0 = 0 := Finset.sum_eq_zero fun i _ => i.elim0
  rw [← hb, ← spaceAtExtend_eq_map]
  obtain ⟨⟨v | v, x⟩, rfl⟩ := Quot.exists_rep q <;> rfl

variable [Group G]

theorem label_hom {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (g : G) (q : (optionSpectrum G).spaceAt V) :
    label V (spaceAtHom (optionTranslate G g) q) = (label V q).map (g * ·) := by
  obtain ⟨⟨v | v, x⟩, rfl⟩ := Quot.exists_rep q <;> rfl

variable [TopologicalSpace G] (𝒰 : GUniverse G U) (H : Subgroup G) [H.Normal]

/-- The geometric fixed points of a spectrum with free orbits vanish. -/
theorem subsingleton_geometricFixedPoints_free (hH : H ≠ ⊥) (n : ℕ) :
    Subsingleton (((geometricFixedPoints 𝒰 H).obj (optionGSpectrum G)).V.X n) := by
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hH
  have hbase (V : FreePart 𝒰 H) (x : ((fixedDiagram 𝒰 H (optionGSpectrum G)).obj V).X n) :
      x = ((fixedDiagram 𝒰 H (optionGSpectrum G)).obj V).base n := by
    refine Subtype.ext (eq_base_of_label ?_)
    have h := congrArg (label _) (x.2 g g.2)
    have h' := (label_hom g.1 _).symm.trans ((label_map _ _).symm.trans h)
    cases e : label _ x.1 with
    | none => rfl
    | some a =>
      rw [e] at h'
      exact (hg (Subtype.ext (mul_eq_right.1 (Option.some_injective _ h')))).elim
  have (z : ((geometricFixedPoints 𝒰 H).obj (optionGSpectrum G)).V.X n) :
      z = ((geometricFixedPoints 𝒰 H).obj (optionGSpectrum G)).V.base n := by
    induction z using spectrumHocolim.ind with
    | h₀ => rfl
    | h k c t x =>
      exact (congrArg _ (hbase _ x)).trans
        (spectrumHocolim.mk_base (D := fixedDiagram 𝒰 H (optionGSpectrum G)) c t)
  exact ⟨fun z z' => (this z).trans (this z').symm⟩

/-- The geometric fixed points of a spectrum with trivial action do not vanish, if it has a point
besides the base point. -/
theorem nontrivial_geometricFixedPoints_trivial (n : ℕ) : Nontrivial
    (((geometricFixedPoints 𝒰 H).obj (Action.trivial G (optionSpectrum G))).V.X n) :=
  ⟨(fromFixedPoints 𝒰 H (Action.trivial G (optionSpectrum G))).f n
      ⟨some (1 : G), fun _ _ => rfl⟩,
    (fromFixedPoints 𝒰 H (Action.trivial G (optionSpectrum G))).f n ⟨none, fun _ _ => rfl⟩,
    fun h => Option.some_ne_none (1 : G) (congrArg Subtype.val
      (injective_fromFixedPoints 𝒰 H (Action.trivial G (optionSpectrum G)) n h))⟩

/-- The geometric fixed points are not a constant functor. -/
theorem isEmpty_iso_const (hH : H ≠ ⊥) (Y : GSpectrum.{u} (G ⧸ H)) :
    IsEmpty (geometricFixedPoints 𝒰 H ≅ (Functor.const _).obj Y) := by
  refine ⟨fun e => ?_⟩
  let i : (geometricFixedPoints 𝒰 H).obj (Action.trivial G (optionSpectrum G)) ≅
      (geometricFixedPoints 𝒰 H).obj (optionGSpectrum G) :=
    e.app (Action.trivial G (optionSpectrum G)) ≪≫ (e.app (optionGSpectrum G)).symm
  have := subsingleton_geometricFixedPoints_free 𝒰 H hH 0
  have := nontrivial_geometricFixedPoints_trivial 𝒰 H 0
  exact not_subsingleton _ (injective_of_isIso i.hom.hom 0).subsingleton

end Free

end ComplementaryLemmas.UniverseFixedPointsSanity

end
