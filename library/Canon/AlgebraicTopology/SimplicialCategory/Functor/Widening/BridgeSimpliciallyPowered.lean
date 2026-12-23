import Canon.AlgebraicTopology.SimplicialCategory.Functor

universe v u

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimpliciallyPoweredBridge

open SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- In a simplicially powered category there is a functor
`⊗ : sSet × C ⥤ C`: morphisms `K ⊗ X ⟶ Y` correspond to maps `K ⟶ Map(X, Y)`, naturally in `K`,
`X` and `Y`, and, per object, `Map(K ⊗ X, Y) ≅ [K, Map(X, Y)]` (not stated natural) (Dugger's axiom
(1)). -/
theorem exists_tensorFunctor [SimpliciallyPowered C] :
    ∃ (T : SSet.{v} × C ⥤ C) (e : ∀ (K : SSet.{v}) (X Y : C),
        (T.obj (K, X) ⟶ Y) ≃ (K ⟶ (X ⟶[SSet.{v}] Y))),
      (∀ {K K' : SSet.{v}} {X X' : C} (f : K ⟶ K') (g : X ⟶ X') (Y : C)
          (h : T.obj (K', X') ⟶ Y),
        e K X Y (T.map ((f, g) : (K, X) ⟶ (K', X')) ≫ h) =
          f ≫ e K' X' Y h ≫ eHomWhiskerRight SSet.{v} g Y) ∧
      (∀ (K : SSet.{v}) (X : C) {Y Y' : C} (h : T.obj (K, X) ⟶ Y) (k : Y ⟶ Y'),
        e K X Y' (h ≫ k) = e K X Y h ≫ eHomWhiskerLeft SSet.{v} X k) ∧
      ∀ (K : SSet.{v}) (X Y : C),
        Nonempty ((T.obj (K, X) ⟶[SSet.{v}] Y) ≅ (ihom K).obj (X ⟶[SSet.{v}] Y)) := by
  have key : ∀ {K : SSet.{v}} {X : C} (t : EnrichedTensor SSet.{v} K X) (Y : C)
      (h : t.obj ⟶ Y),
      (ρ_ K).inv ≫ MonoidalClosed.uncurry (eHomEquiv SSet.{v} h ≫ (t.homIso Y).hom) =
        t.unit ≫ eHomWhiskerLeft SSet.{v} X h := by
    intro K X t Y h
    simp only [EnrichedTensor.homIso, asIso_hom, tensorComparison,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, eHomWhiskerLeft]
    rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  have bij : ∀ {K : SSet.{v}} {X : C} (t : EnrichedTensor SSet.{v} K X) (Y : C),
      Function.Bijective (fun h : t.obj ⟶ Y => t.unit ≫ eHomWhiskerLeft SSet.{v} X h) := by
    intro K X t Y
    let E : (t.obj ⟶ Y) ≃ (K ⟶ (X ⟶[SSet.{v}] Y)) :=
      (eHomEquiv SSet.{v}).trans ((Iso.homCongr (Iso.refl _) (t.homIso Y)).trans
        (((ihom.adjunction K).homEquiv _ _).symm.trans (Iso.homCongr (ρ_ K) (Iso.refl _))))
    have hE : ⇑E = fun h : t.obj ⟶ Y => t.unit ≫ eHomWhiskerLeft SSet.{v} X h := by
      funext h
      rw [← key]
      simp [E, Iso.homCongr_apply, MonoidalClosed.uncurry]
    rw [← hE]
    exact E.bijective
  let t : ∀ (K : SSet.{v}) (X : C), EnrichedTensor SSet.{v} K X := fun K X =>
    (EnrichedCategory.Tensored.nonempty_tensor K X).some
  let e : ∀ (K : SSet.{v}) (X Y : C), ((t K X).obj ⟶ Y) ≃ (K ⟶ (X ⟶[SSet.{v}] Y)) :=
    fun K X Y => Equiv.ofBijective _ (bij (t K X) Y)
  have he : ∀ K X Y (h : (t K X).obj ⟶ Y), e K X Y h = (t K X).unit ≫
      eHomWhiskerLeft SSet.{v} X h := fun _ _ _ _ => rfl
  have natY : ∀ (K : SSet.{v}) (X : C) {Y Y' : C} (h : (t K X).obj ⟶ Y) (k : Y ⟶ Y'),
      e K X Y' (h ≫ k) = e K X Y h ≫ eHomWhiskerLeft SSet.{v} X k := by
    intro K X Y Y' h k
    simp only [he, eHomWhiskerLeft_comp, Category.assoc]
  let m : ∀ {d d' : SSet.{v} × C}, (d ⟶ d') → ((t d.1 d.2).obj ⟶ (t d'.1 d'.2).obj) :=
    fun {d d'} φ => (e d.1 d.2 _).symm
      (φ.1 ≫ (t d'.1 d'.2).unit ≫ eHomWhiskerRight SSet.{v} φ.2 _)
  have natKX : ∀ {d d' : SSet.{v} × C} (φ : d ⟶ d') (Y : C) (h : (t d'.1 d'.2).obj ⟶ Y),
      e d.1 d.2 Y (m φ ≫ h) = φ.1 ≫ e d'.1 d'.2 Y h ≫ eHomWhiskerRight SSet.{v} φ.2 Y := by
    intro d d' φ Y h
    rw [natY, Equiv.apply_symm_apply, he]
    simp only [Category.assoc, eHom_whisker_exchange]
  refine ⟨{ obj := fun d => (t d.1 d.2).obj, map := m, map_id := ?_, map_comp := ?_ },
    e, ?_, natY, ?_⟩
  · intro d
    apply (e d.1 d.2 _).injective
    simp only [m]
    rw [Equiv.apply_symm_apply]
    simp only [he, eHomWhiskerLeft_id, prod_id_fst, prod_id_snd, eHomWhiskerRight_id,
      Category.id_comp, Category.comp_id]
  · intro d d' d'' φ ψ
    apply (e d.1 d.2 _).injective
    rw [natKX, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [prod_comp_fst, prod_comp_snd, eHomWhiskerRight_comp, Category.assoc]
  · intro K K' X X' f g Y h
    exact natKX ((f, g) : (K, X) ⟶ (K', X')) Y h
  · intro K X Y
    exact ⟨(t K X).homIso Y⟩

/-- In a simplicially powered category there is a functor
`F : sSetᵒᵖ × C ⥤ C`: morphisms `X ⟶ F(K, Y)` correspond to maps `K ⟶ Map(X, Y)`, naturally in
`K`, `Y` and `X`, and, per object, `Map(X, F(K, Y)) ≅ [K, Map(X, Y)]` (not stated natural) (Dugger's
axiom (1)). -/
theorem exists_cotensorFunctor [SimpliciallyPowered C] :
    ∃ (P : SSet.{v}ᵒᵖ × C ⥤ C) (e : ∀ (K : SSet.{v}) (Y X : C),
        (X ⟶ P.obj (op K, Y)) ≃ (K ⟶ (X ⟶[SSet.{v}] Y))),
      (∀ {K K' : SSet.{v}} {Y Y' : C} (f : K' ⟶ K) (g : Y ⟶ Y') (X : C)
          (h : X ⟶ P.obj (op K, Y)),
        e K' Y' X (h ≫ P.map ((f.op, g) : (op K, Y) ⟶ (op K', Y'))) =
          f ≫ e K Y X h ≫ eHomWhiskerLeft SSet.{v} X g) ∧
      (∀ (K : SSet.{v}) (Y : C) {X X' : C} (k : X' ⟶ X) (h : X ⟶ P.obj (op K, Y)),
        e K Y X' (k ≫ h) = e K Y X h ≫ eHomWhiskerRight SSet.{v} k Y) ∧
      ∀ (K : SSet.{v}) (X Y : C),
        Nonempty ((X ⟶[SSet.{v}] P.obj (op K, Y)) ≅ (ihom K).obj (X ⟶[SSet.{v}] Y)) := by
  have key : ∀ {K : SSet.{v}} {Y : C} (p : EnrichedCotensor SSet.{v} K Y) (X : C)
      (h : X ⟶ p.obj),
      (ρ_ K).inv ≫ MonoidalClosed.uncurry (eHomEquiv SSet.{v} h ≫ (p.homIso X).hom) =
        p.counit ≫ eHomWhiskerRight SSet.{v} h Y := by
    intro K Y p X h
    simp only [EnrichedCotensor.homIso, asIso_hom, cotensorComparison,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, eHomWhiskerRight]
    rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc,
      rightUnitor_inv_braiding_assoc, ← leftUnitor_inv_naturality_assoc]
  have bij : ∀ {K : SSet.{v}} {Y : C} (p : EnrichedCotensor SSet.{v} K Y) (X : C),
      Function.Bijective (fun h : X ⟶ p.obj => p.counit ≫ eHomWhiskerRight SSet.{v} h Y) := by
    intro K Y p X
    let E : (X ⟶ p.obj) ≃ (K ⟶ (X ⟶[SSet.{v}] Y)) :=
      (eHomEquiv SSet.{v}).trans ((Iso.homCongr (Iso.refl _) (p.homIso X)).trans
        (((ihom.adjunction K).homEquiv _ _).symm.trans (Iso.homCongr (ρ_ K) (Iso.refl _))))
    have hE : ⇑E = fun h : X ⟶ p.obj => p.counit ≫ eHomWhiskerRight SSet.{v} h Y := by
      funext h
      rw [← key]
      simp [E, Iso.homCongr_apply, MonoidalClosed.uncurry]
    rw [← hE]
    exact E.bijective
  let p : ∀ (K : SSet.{v}) (Y : C), EnrichedCotensor SSet.{v} K Y := fun K Y =>
    (EnrichedCategory.Cotensored.nonempty_cotensor K Y).some
  let e : ∀ (K : SSet.{v}) (Y X : C), (X ⟶ (p K Y).obj) ≃ (K ⟶ (X ⟶[SSet.{v}] Y)) :=
    fun K Y X => Equiv.ofBijective _ (bij (p K Y) X)
  have he : ∀ K Y X (h : X ⟶ (p K Y).obj), e K Y X h = (p K Y).counit ≫
      eHomWhiskerRight SSet.{v} h Y := fun _ _ _ _ => rfl
  have natX : ∀ (K : SSet.{v}) (Y : C) {X X' : C} (k : X' ⟶ X) (h : X ⟶ (p K Y).obj),
      e K Y X' (k ≫ h) = e K Y X h ≫ eHomWhiskerRight SSet.{v} k Y := by
    intro K Y X X' k h
    simp only [he, eHomWhiskerRight_comp, Category.assoc]
  let m : ∀ {d d' : SSet.{v}ᵒᵖ × C}, (d ⟶ d') →
      ((p d.1.unop d.2).obj ⟶ (p d'.1.unop d'.2).obj) :=
    fun {d d'} φ => (e d'.1.unop d'.2 _).symm
      (φ.1.unop ≫ (p d.1.unop d.2).counit ≫ eHomWhiskerLeft SSet.{v} (p d.1.unop d.2).obj φ.2)
  have natKY : ∀ {d d' : SSet.{v}ᵒᵖ × C} (φ : d ⟶ d') (X : C) (h : X ⟶ (p d.1.unop d.2).obj),
      e d'.1.unop d'.2 X (h ≫ m φ) =
        φ.1.unop ≫ e d.1.unop d.2 X h ≫ eHomWhiskerLeft SSet.{v} X φ.2 := by
    intro d d' φ X h
    rw [natX, Equiv.apply_symm_apply, he]
    simp only [Category.assoc, eHom_whisker_exchange]
  refine ⟨{ obj := fun d => (p d.1.unop d.2).obj, map := m, map_id := ?_, map_comp := ?_ },
    e, ?_, natX, ?_⟩
  · intro d
    apply (e d.1.unop d.2 _).injective
    simp only [m]
    rw [Equiv.apply_symm_apply]
    simp only [he, eHomWhiskerRight_id, prod_id_fst, prod_id_snd, unop_id, eHomWhiskerLeft_id,
      Category.id_comp, Category.comp_id]
  · intro d d' d'' φ ψ
    apply (e d''.1.unop d''.2 _).injective
    rw [natKY, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [prod_comp_fst, prod_comp_snd, unop_comp, eHomWhiskerLeft_comp, Category.assoc]
  · intro K K' Y Y' f g X h
    exact natKY ((f.op, g) : (op K, Y) ⟶ (op K', Y')) X h
  · intro K X Y
    exact ⟨(p K Y).homIso X⟩

end CategoryTheory.SimpliciallyPoweredBridge
