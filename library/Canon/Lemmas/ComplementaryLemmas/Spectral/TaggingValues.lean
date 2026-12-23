import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.ExtensionOfScalars

/-!
# Taggings as families of maps

A `G₀`-tagging `(I, μ, α)` of a functor `G` on `π₀A`-algebras gives a map `G₀(X) → G(Y)` for every
ring map from an `R₀`-algebra `X` to a `π₀A`-algebra `Y` that agrees with `μ`. Two taggings are
equivalent if, modulo an ideal of definition, they give the same maps. In this form it is clear that
extension of scalars of taggings respects composites.

## Main results

* `ComplementaryLemmas.TaggingValue.isCompatible_iff`: compatible taggings are those with the same values.
* `ComplementaryLemmas.TaggingValue.carriesTaggings_id`, `ComplementaryLemmas.TaggingValue.carriesTaggings_comp`:
  identities and composites carry classes of taggings to each other.
-/

universe w v u

open CategoryTheory
open CommAlgCat (restrictScalars restrictScalarsCompIso)

noncomputable section

namespace ComplementaryLemmas.TaggingValue

open AdicEInfinityRing

section Algebras

variable {S : Type u} [CommRing S]

/-- A ring map between algebras that commutes with the structure maps, as a map of algebras. -/
def algHom {X Y : CommAlgCat.{u} S} (e : X →+* Y)
    (h : ∀ s, e (algebraMap S X s) = algebraMap S Y s) : X ⟶ Y :=
  CommAlgCat.ofHom { e with commutes' := h }

/-- An algebra over `S` on which an ideal `I` is zero, as an algebra over `S/I`. -/
def quotientAlgebra (I : Ideal S) (Y : CommAlgCat.{u} S) (h : ∀ a ∈ I, algebraMap S Y a = 0) :
    CommAlgCat.{u} (S ⧸ I) :=
  letI : Algebra (S ⧸ I) Y := (Ideal.Quotient.lift I (algebraMap _ Y) h).toAlgebra
  CommAlgCat.of _ Y

end Algebras

variable {P : Operad.EInfinityPair.{u}} {R₀ : Type u} [CommRing R₀] {V : Type v} [Category.{w} V]
  {A A' : AdicEInfinityRing P} {G₀ : CommAlgCat.{u} R₀ ⥤ V} {G : CommAlgCat.{u} A.pi0.ring ⥤ V}

/-- `e : X → Y` is a ring map from an `R₀`-algebra to a `π₀A`-algebra that agrees with the map
`μ : R₀ → π₀A/I` of a tagging. -/
def Fits (t : Tagging A G₀ G) {X : CommAlgCat.{u} R₀} {Y : CommAlgCat.{u} A.pi0.ring}
    (e : X →+* Y) : Prop :=
  ∀ r a, t.μ r = Ideal.Quotient.mk t.I a → e (algebraMap R₀ X r) = algebraMap A.pi0.ring Y a

variable {t : Tagging A G₀ G} {X X' : CommAlgCat.{u} R₀} {Y Y' : CommAlgCat.{u} A.pi0.ring}
  {e : X →+* Y}

theorem Fits.algebraMap_eq_zero (h : Fits t e) {a : A.pi0.ring} (ha : a ∈ t.I) :
    algebraMap A.pi0.ring Y a = 0 := by
  rw [← h 0 a (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem.2 ha]), map_zero, map_zero]

/-- The ring map `e`, as a map of `R₀`-algebras. -/
def valueSource (h : Fits t e) : X ⟶ (restrictScalars t.μ).obj
    (quotientAlgebra t.I Y fun _ => h.algebraMap_eq_zero) :=
  algHom e fun r => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (t.μ r)
    refine (h r a ha.symm).trans ?_
    change _ = algebraMap (A.pi0.ring ⧸ t.I)
      (quotientAlgebra t.I Y fun _ => h.algebraMap_eq_zero) (t.μ r)
    rw [← ha]
    rfl

/-- The identity, as a map of `π₀A`-algebras. -/
def valueTarget (h : Fits t e) : (restrictScalars (Ideal.Quotient.mk t.I)).obj
    (quotientAlgebra t.I Y fun _ => h.algebraMap_eq_zero) ⟶ Y :=
  algHom (RingHom.id Y) fun _ => rfl

/-- The map `G₀(X) → G(Y)` that a tagging gives for a ring map `X → Y`. -/
def value (t : Tagging A G₀ G) (e : X →+* Y) (h : Fits t e) : G₀.obj X ⟶ G.obj Y :=
  G₀.map (valueSource h) ≫ t.α.hom.app _ ≫ G.map (valueTarget h)

theorem map_comp_app_comp_map (h : Fits t e) {C : CommAlgCat.{u} (A.pi0.ring ⧸ t.I)}
    (u : X ⟶ (restrictScalars t.μ).obj C) (v : (restrictScalars (Ideal.Quotient.mk t.I)).obj C ⟶ Y)
    (huv : ∀ x, v.hom (u.hom x) = e x) :
    G₀.map u ≫ t.α.hom.app C ≫ G.map v = value t e h := by
  let f : C ⟶ quotientAlgebra t.I Y fun _ => h.algebraMap_eq_zero :=
    algHom v.hom.toRingHom fun q => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact v.hom.commutes a
  have h₁ : u ≫ (restrictScalars t.μ).map f = valueSource h := CommAlgCat.hom_ext (AlgHom.ext huv)
  have h₂ : (restrictScalars (Ideal.Quotient.mk t.I)).map f ≫ valueTarget h = v :=
    CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  have hn := t.α.hom.naturality f
  simp only [Functor.comp_map] at hn
  rw [value, ← h₁, ← h₂, G₀.map_comp, G.map_comp, Category.assoc, reassoc_of% hn]

theorem map_comp_value_comp_map (u : X' ⟶ X) (v : Y ⟶ Y') (h : Fits t e) {e' : X' →+* Y'}
    (h' : Fits t e') (huv : ∀ x, v.hom (e (u.hom x)) = e' x) :
    G₀.map u ≫ value t e h ≫ G.map v = value t e' h' := by
  rw [value]
  simp only [Category.assoc, ← G.map_comp]
  rw [← G₀.map_comp_assoc]
  exact map_comp_app_comp_map h' _ _ huv

theorem value_map (v : Y ⟶ Y') (h : Fits t e) {e' : X →+* Y'} (h' : Fits t e')
    (hv : ∀ x, v.hom (e x) = e' x) : value t e h ≫ G.map v = value t e' h' := by
  rw [← map_comp_value_comp_map (𝟙 X) v h h' hv, G₀.map_id, Category.id_comp]

/-- The identity of a ring, for two structures of an algebra on it. -/
def sameRing {S S' T : Type u} [CommRing S] [CommRing S'] [CommRing T] (φ : S →+* T)
    (ψ : S' →+* T) (B : CommAlgCat.{u} T) :
    (restrictScalars φ).obj B →+* (restrictScalars ψ).obj B :=
  RingHom.id B

section Reduce

variable {J : Ideal A.pi0.ring} (h : t.I ≤ J) {χ : R₀ →+* A.pi0.ring ⧸ J}
  (hχ : ∀ r, Ideal.Quotient.factor h (t.μ r) = χ r) (B : CommAlgCat.{u} (A.pi0.ring ⧸ J))

include hχ in
theorem fits_reduce : Fits t (sameRing χ (Ideal.Quotient.mk J) B) := fun r _ ha =>
  congrArg (algebraMap (A.pi0.ring ⧸ J) B) ((hχ r).symm.trans (congrArg _ ha))

theorem reduce_app : (t.reduce h χ hχ).hom.app B = value t _ (fits_reduce h hχ B) :=
  map_comp_app_comp_map (fits_reduce h hχ B) ((restrictScalarsCompIso t.μ _ χ hχ).inv.app B)
    ((restrictScalarsCompIso _ _ _ (Ideal.Quotient.factor_mk h)).hom.app B) fun _ => rfl

end Reduce

section Map

variable (φ : A.pi0.ring →+* A'.pi0.ring) {Z : CommAlgCat.{u} A'.pi0.ring}

/-- A ring map to an algebra over `π₀A'`, as one to an algebra over `π₀A`. -/
def restrict (e : X →+* Z) : X →+* (restrictScalars φ).obj Z := e

variable {φ} {J : Ideal A'.pi0.ring} {hJ : IsIdealOfDefinition J} {h : t.I.map φ ≤ J}

theorem fits_map {e : X →+* Z} (he : Fits (t.map φ J hJ h) e) : Fits t (restrict φ e) :=
  fun r a ha => he r (φ a) (congrArg (Ideal.quotientMap J φ (Ideal.map_le_iff_le_comap.1 h)) ha)

/-- Extension of scalars does not change the maps that a tagging gives. -/
theorem value_tagging_map (e : X →+* Z) (he : Fits (t.map φ J hJ h) e) :
    value (t.map φ J hJ h) e he = value t (restrict φ e) (fits_map he) := by
  let C := quotientAlgebra J Z fun _ => he.algebraMap_eq_zero
  let a := (restrictScalarsCompIso t.μ (Ideal.quotientMap J φ (Ideal.map_le_iff_le_comap.1 h))
    (t.map φ J hJ h).μ fun _ => rfl).inv.app C
  let b := (restrictScalarsCompIso (Ideal.Quotient.mk t.I) _ ((Ideal.Quotient.mk J).comp φ)
    fun _ => Ideal.quotientMap_mk (H := Ideal.map_le_iff_le_comap.1 h)).hom.app C
  let c := (restrictScalarsCompIso φ (Ideal.Quotient.mk J) ((Ideal.Quotient.mk J).comp φ)
    fun _ => rfl).inv.app C
  calc
    _ = G₀.map (valueSource he) ≫ (G₀.map a ≫ t.α.hom.app _ ≫ G.map b ≫ G.map c) ≫
        G.map ((restrictScalars φ).map (valueTarget he)) := rfl
    _ = G₀.map (valueSource he ≫ a) ≫ t.α.hom.app _ ≫
        G.map (b ≫ c ≫ (restrictScalars φ).map (valueTarget he)) := by
      rw [G.map_comp, G.map_comp]
      simp only [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (G₀.map_comp (valueSource he) a).symm)
    _ = _ := map_comp_app_comp_map (fits_map he) _ _ fun _ => rfl

end Map

section Agree

variable {G' G'' : CommAlgCat.{u} A.pi0.ring ⥤ V} {f : G ⟶ G'} {t' : Tagging A G₀ G'}

/-- Modulo an ideal of definition `J`, the map `f : G → G'` takes the tagging `t` to `t'`. -/
structure Agree (f : G ⟶ G') (t : Tagging A G₀ G) (t' : Tagging A G₀ G')
    (J : Ideal A.pi0.ring) : Prop where
  isIdealOfDefinition : IsIdealOfDefinition J
  le : t.I ≤ J
  le' : t'.I ≤ J
  sub_mem {r : R₀} {a a' : A.pi0.ring} : t.μ r = Ideal.Quotient.mk t.I a →
    t'.μ r = Ideal.Quotient.mk t'.I a' → a - a' ∈ J
  value_eq {X : CommAlgCat.{u} R₀} {Y : CommAlgCat.{u} A.pi0.ring} (e : X →+* Y) (h : Fits t e)
    (h' : Fits t' e) : (∀ a ∈ J, algebraMap A.pi0.ring Y a = 0) →
      value t e h ≫ f.app Y = value t' e h'

theorem Agree.fits {J : Ideal A.pi0.ring} (H : Agree f t t' J) (h : Fits t e)
    (hY : ∀ a ∈ J, algebraMap A.pi0.ring Y a = 0) : Fits t' e := fun r a' ha' => by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (t.μ r)
  rw [h r a ha.symm, ← sub_eq_zero, ← map_sub]
  exact hY _ (H.sub_mem ha.symm ha')

theorem value_eq_reduce {J : Ideal A.pi0.ring} (h : t.I ≤ J) {χ : R₀ →+* A.pi0.ring ⧸ J}
    (hχ : ∀ r, Ideal.Quotient.factor h (t.μ r) = χ r) (he : Fits t e)
    {B : CommAlgCat.{u} (A.pi0.ring ⧸ J)} (u : X ⟶ (restrictScalars χ).obj B)
    (v : (restrictScalars (Ideal.Quotient.mk J)).obj B ⟶ Y) (huv : ∀ x, v.hom (u.hom x) = e x) :
    value t e he = G₀.map u ≫ (t.reduce h χ hχ).hom.app B ≫ G.map v := by
  rw [reduce_app h hχ B]
  exact (map_comp_value_comp_map u v (fits_reduce h hχ B) he huv).symm

theorem isCompatible_iff : t.IsCompatible f t' ↔ ∃ J, Agree f t t' J := by
  constructor
  · rintro ⟨J, hJ, h, h', χ, hχ, hχ', H⟩
    refine ⟨J, hJ, h, h', fun {r a a'} ha ha' => ?_, fun {X Y} e he he' hY => ?_⟩
    · rw [← Ideal.Quotient.eq]
      have h₁ := (hχ r).symm.trans (congrArg _ ha)
      have h₂ := (hχ' r).symm.trans (congrArg _ ha')
      exact h₁.symm.trans h₂
    · let B := quotientAlgebra J Y hY
      let u : X ⟶ (restrictScalars χ).obj B := algHom e fun r => by
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (t.μ r)
        refine (he r a ha.symm).trans ?_
        change _ = algebraMap (A.pi0.ring ⧸ J) B (χ r)
        rw [← hχ, ← ha]
        rfl
      let v : (restrictScalars (Ideal.Quotient.mk J)).obj B ⟶ Y :=
        algHom (RingHom.id Y) fun _ => rfl
      have H' : (t.reduce h χ hχ).hom.app B ≫
          f.app ((restrictScalars (Ideal.Quotient.mk J)).obj B) = (t'.reduce h' χ hχ').hom.app B :=
        congrArg (fun k => k.app B) H
      rw [value_eq_reduce h hχ he u v fun _ => rfl, value_eq_reduce h' hχ' he' u v fun _ => rfl,
        ← H']
      simp only [Category.assoc, f.naturality]
  · rintro ⟨J, hJ, h, h', hμ, H⟩
    have hχ' (r) : Ideal.Quotient.factor h' (t'.μ r) = (Ideal.Quotient.factor h).comp t.μ r := by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (t.μ r)
      obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (t'.μ r)
      rw [RingHom.comp_apply, ← ha, ← ha']
      exact (Ideal.Quotient.eq.2 (hμ ha.symm ha'.symm)).symm
    refine ⟨J, hJ, h, h', _, fun _ => rfl, hχ', NatTrans.ext (funext fun B => ?_)⟩
    refine (congrArg (· ≫ _) (reduce_app h (fun _ => rfl) B)).trans
      (.trans ?_ (reduce_app h' hχ' B).symm)
    refine H _ _ _ fun a ha => ?_
    change algebraMap (A.pi0.ring ⧸ J) B (Ideal.Quotient.mk J a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

end Agree

section Ideals

variable {S : Type*} [CommRing S] [TopologicalSpace S] {J L : Ideal S}

/-- An ideal of definition stays one if a finitely generated ideal is added to it, of which a power
lies in it. -/
theorem isIdealOfDefinition_sup_of_pow_le (hJ : IsIdealOfDefinition J) (hL : L.FG) {k : ℕ}
    (hk : L ^ k ≤ J) : IsIdealOfDefinition (J ⊔ L) := by
  have : IsTopologicalRing S := by
    have h := hJ.2
    unfold IsAdic at h
    rw [h]
    exact (Ideal.nonarchimedean J).toIsTopologicalRing
  obtain ⟨hJo, hJn⟩ := isAdic_iff.1 hJ.2
  refine ⟨Submodule.FG.sup hJ.1 hL, isAdic_iff.2 ⟨fun n => Submodule.isOpen_mono
    (Ideal.pow_right_mono le_sup_left n) (hJo n), fun s hs => ?_⟩⟩
  obtain ⟨n, hn⟩ := hJn s hs
  refine ⟨n + k * n, fun x hx => hn ?_⟩
  have hle : J ^ n ⊔ L ^ (k * n) ≤ J ^ n :=
    sup_le le_rfl (pow_mul L k n ▸ Ideal.pow_right_mono hk n)
  exact hle (Ideal.sup_pow_add_le_pow_sup_pow hx)

/-- A power of an ideal of definition lies in any other one. -/
theorem exists_pow_le (hJ : IsIdealOfDefinition J) (hL : IsIdealOfDefinition L) :
    ∃ k, L ^ k ≤ J := by
  have : IsTopologicalRing S := by
    have h := hJ.2
    unfold IsAdic at h
    rw [h]
    exact (Ideal.nonarchimedean J).toIsTopologicalRing
  exact (isAdic_iff.1 hL.2).2 J ((pow_one J ▸ (isAdic_iff.1 hJ.2).1 1).mem_nhds J.zero_mem)

theorem isIdealOfDefinition_sup (hJ : IsIdealOfDefinition J) (hL : IsIdealOfDefinition L) :
    IsIdealOfDefinition (J ⊔ L) :=
  (exists_pow_le hJ hL).elim fun _ => isIdealOfDefinition_sup_of_pow_le hJ hL.1

end Ideals

section Classes

variable {t' t'' : Tagging A G₀ G} {J J' : Ideal A.pi0.ring}

theorem agree_id_symm (H : Agree (𝟙 G) t t' J) : Agree (𝟙 G) t' t J where
  isIdealOfDefinition := H.isIdealOfDefinition
  le := H.le'
  le' := H.le
  sub_mem ha ha' := neg_sub (_ : A.pi0.ring) _ ▸ J.neg_mem (H.sub_mem ha' ha)
  value_eq e h h' hY := by
    have := H.value_eq e h' h hY
    rw [NatTrans.id_app, Category.comp_id] at this ⊢
    exact this.symm

theorem agree_id_trans (H : Agree (𝟙 G) t t' J) (H' : Agree (𝟙 G) t' t'' J') :
    Agree (𝟙 G) t t'' (J ⊔ J') where
  isIdealOfDefinition := isIdealOfDefinition_sup H.isIdealOfDefinition H'.isIdealOfDefinition
  le := H.le.trans le_sup_left
  le' := H'.le'.trans le_sup_right
  sub_mem {r a a''} ha ha'' := by
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (t'.μ r)
    rw [← sub_add_sub_cancel a a' a'']
    exact add_mem (Ideal.mem_sup_left (H.sub_mem ha ha'.symm))
      (Ideal.mem_sup_right (H'.sub_mem ha'.symm ha''))
  value_eq e h h'' hY := by
    have h₁ := H.fits h fun a ha => hY a (Ideal.mem_sup_left ha)
    have h₂ := H.value_eq e h h₁ fun a ha => hY a (Ideal.mem_sup_left ha)
    rw [NatTrans.id_app, Category.comp_id] at h₂
    rw [h₂]
    exact H'.value_eq e h₁ h'' fun a ha => hY a (Ideal.mem_sup_right ha)

theorem agree_id_refl (t : Tagging A G₀ G) : Agree (𝟙 G) t t t.I where
  isIdealOfDefinition := t.isIdealOfDefinition
  le := le_rfl
  le' := le_rfl
  sub_mem ha ha' := Ideal.Quotient.eq.1 (ha.symm.trans ha')
  value_eq _ _ _ _ := by rw [NatTrans.id_app, Category.comp_id]

/-- Taggings in one class agree modulo an ideal of definition. -/
theorem exists_agree_of_eqvGen (h : Relation.EqvGen Tagging.Rel t t') :
    ∃ J, Agree (𝟙 G) t t' J := by
  induction h with
  | rel t t' r =>
    obtain ⟨J, hJ, h, h', hμ, e⟩ := r
    exact isCompatible_iff.1 ⟨J, hJ, h, h', _, fun _ => rfl, hμ, by
      rw [Functor.whiskerLeft_id', Category.comp_id]; exact e⟩
  | refl t => exact ⟨_, agree_id_refl t⟩
  | symm t t' _ ih => exact ih.imp fun _ => agree_id_symm
  | trans t t' t'' _ _ ih ih' =>
    exact ih.elim fun _ H => ih'.elim fun _ H' => ⟨_, agree_id_trans H H'⟩

end Classes

section Carries

variable {A'' : AdicEInfinityRing P} {G' : CommAlgCat.{u} A'.pi0.ring ⥤ V}
  {G'' : CommAlgCat.{u} A''.pi0.ring ⥤ V}

theorem carriesTaggings_id {φ : A.pi0.ring →+* A.pi0.ring} (hφ : ∀ a, φ a = a)
    {θ : G ⟶ restrictScalars φ ⋙ G}
    (hθ : ∀ Y, ∃ v : Y ⟶ (restrictScalars φ).obj Y, (∀ y, v.hom y = y) ∧ θ.app Y = G.map v)
    (c : Quot (Tagging.Rel (G₀ := G₀) (G := G))) : CarriesTaggings φ θ c c := by
  obtain ⟨t, rfl⟩ := Quot.exists_rep c
  have hI : t.I.map φ ≤ t.I := Ideal.map_le_iff_le_comap.2 fun a ha => by
    rw [Ideal.mem_comap, hφ]
    exact ha
  refine ⟨t, t, t.I, t.isIdealOfDefinition, hI, rfl, rfl, isCompatible_iff.2 ⟨t.I,
    t.isIdealOfDefinition, le_rfl, le_rfl, fun {r a a'} ha ha' => ?_, fun {X Y} e h h' hY => ?_⟩⟩
  · have : Ideal.Quotient.mk t.I (φ a) = Ideal.Quotient.mk t.I a' := ha' ▸
      (congrArg (Ideal.quotientMap t.I φ (Ideal.map_le_iff_le_comap.1 hI)) ha).symm
    rw [hφ] at this
    exact Ideal.Quotient.eq.1 this
  · obtain ⟨v, hv, hv'⟩ := hθ Y
    rw [hv', value_tagging_map]
    exact value_map v h _ fun x => hv _

theorem carriesTaggings_comp {φ : A.pi0.ring →+* A'.pi0.ring} {ψ : A'.pi0.ring →+* A''.pi0.ring}
    {χ : A.pi0.ring →+* A''.pi0.ring} (hχ : ∀ a, χ a = ψ (φ a))
    {θ : G' ⟶ restrictScalars φ ⋙ G} {η : G'' ⟶ restrictScalars ψ ⋙ G'}
    {ζ : G'' ⟶ restrictScalars χ ⋙ G}
    (hζ : ∀ Y, ∃ v : (restrictScalars φ).obj ((restrictScalars ψ).obj Y) ⟶
      (restrictScalars χ).obj Y, (∀ y, v.hom y = y) ∧
        ζ.app Y = η.app Y ≫ θ.app ((restrictScalars ψ).obj Y) ≫ G.map v)
    {c : Quot (Tagging.Rel (G₀ := G₀) (G := G))} {c' : Quot (Tagging.Rel (G₀ := G₀) (G := G'))}
    {c'' : Quot (Tagging.Rel (G₀ := G₀) (G := G''))} (h : CarriesTaggings φ θ c c')
    (h' : CarriesTaggings ψ η c' c'') : CarriesTaggings χ ζ c c'' := by
  obtain ⟨t, t₁, J, hJ, hI, rfl, h₁, H⟩ := h
  obtain ⟨t₂, t'', J', hJ', hI', h₂, rfl, H'⟩ := h'
  obtain ⟨K, HK⟩ := isCompatible_iff.1 H
  obtain ⟨K', HK'⟩ := isCompatible_iff.1 H'
  obtain ⟨K₀, H₀⟩ := exists_agree_of_eqvGen (Quot.eqvGen_exact (h₂.trans h₁.symm))
  have hM := isIdealOfDefinition_sup HK.isIdealOfDefinition H₀.isIdealOfDefinition
  obtain ⟨k, hk⟩ := exists_pow_le t₂.isIdealOfDefinition hM
  have hL : IsIdealOfDefinition (K' ⊔ (K ⊔ K₀).map ψ) :=
    isIdealOfDefinition_sup_of_pow_le HK'.isIdealOfDefinition (hM.1.map ψ) (k := k) <| by
      rw [← Ideal.map_pow]
      exact (Ideal.map_mono hk).trans (hI'.trans HK'.le')
  have hK {a} (ha : a ∈ K) : ψ a ∈ K' ⊔ (K ⊔ K₀).map ψ :=
    Ideal.mem_sup_right (Ideal.mem_map_of_mem ψ (Ideal.mem_sup_left ha))
  have hK₀ {a} (ha : a ∈ K₀) : ψ a ∈ K' ⊔ (K ⊔ K₀).map ψ :=
    Ideal.mem_sup_right (Ideal.mem_map_of_mem ψ (Ideal.mem_sup_right ha))
  have hIL : t.I.map χ ≤ K' ⊔ (K ⊔ K₀).map ψ := Ideal.map_le_iff_le_comap.2 fun a ha => by
    rw [Ideal.mem_comap, hχ]
    exact hK (HK.le' (hI (Ideal.mem_map_of_mem φ ha)))
  refine ⟨t, t'', _, hL, hIL, rfl, rfl, isCompatible_iff.2 ⟨_, hL, HK'.le.trans le_sup_left, le_rfl,
    fun {r a'' b} ha'' hb => ?_, fun {X Y} e h h' hY => ?_⟩⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (t.μ r)
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (t₁.μ r)
    obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (t₂.μ r)
    have e₁ := HK.sub_mem ha₁.symm (congrArg (Ideal.quotientMap J φ
      (Ideal.map_le_iff_le_comap.1 hI)) ha.symm)
    have e₂ := HK'.sub_mem ha'' (congrArg (Ideal.quotientMap J' ψ
      (Ideal.map_le_iff_le_comap.1 hI')) ha₂.symm)
    have e₃ := H₀.sub_mem ha₂.symm ha₁.symm
    have e₄ : χ a - b ∈ K' ⊔ (K ⊔ K₀).map ψ := Ideal.Quotient.eq.1 ((congrArg (Ideal.quotientMap _ χ
      (Ideal.map_le_iff_le_comap.1 hIL)) ha).trans hb)
    have e₅ := add_mem (add_mem (Ideal.mem_sup_left e₂) (hK₀ e₃)) (add_mem (hK e₁) e₄)
    rw [map_sub, map_sub, hχ] at e₅
    convert e₅ using 1
    ring
  · obtain ⟨v, hv, hv'⟩ := hζ Y
    have hY₁ : ∀ a ∈ K', algebraMap A''.pi0.ring Y a = 0 := fun a ha => hY a (Ideal.mem_sup_left ha)
    have f₂ := HK'.fits h hY₁
    have f₁ := H₀.fits (fits_map f₂) fun a ha => hY _ (hK₀ ha)
    have f₀ := HK.fits f₁ fun a ha => hY _ (hK ha)
    have e₂ := HK'.value_eq e h f₂ hY₁
    have e₁ := H₀.value_eq (restrict ψ e) (fits_map f₂) f₁ fun a ha => hY _ (hK₀ ha)
    have e₀ := HK.value_eq (restrict ψ e) f₁ f₀ fun a ha => hY _ (hK ha)
    rw [NatTrans.id_app, Category.comp_id] at e₁
    rw [value_tagging_map] at e₂ e₀
    rw [hv', reassoc_of% e₂, e₁, reassoc_of% e₀, value_tagging_map]
    exact value_map v _ _ fun x => hv _

end Carries

end ComplementaryLemmas.TaggingValue
