/-
Isomorphisms of two objects are representable as soon as they are so locally for the fppf
topology.
-/
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Glue
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Morphisms
import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Affine diagonals are local for the fppf topology

Let maps glue along fppf coverings in a category fibred in groupoids over schemes over `B`. If the
isomorphisms of two objects over `T` are represented by affine schemes over the members of a
covering sieve of `T`, these schemes descend to one over `T`, which represents them.

The descent is done in four steps: the representing schemes descend, maps into the descended
object factor over the members, the map to the second object glues, and so do maps to the
descended object.

## Main results

* `CategoryTheory.Functor.exists_universalPair_of_local`.
* `CategoryTheory.Functor.hasSchematicDiagonal_isAffineHom_of_atlas`: an affine fppf presentation
  by the base makes the diagonal affine.
-/

noncomputable section

universe w v u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.SieveDescent

namespace CategoryTheory.Functor

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ Over B}
  [p.IsFiberedInGroupoids]

/-- A lift of a map, with its projection written out. -/
theorem exists_lift_eq (a : 𝒳) {U : Over B} (f : U ⟶ p.obj a) :
    ∃ (d : 𝒳) (δ : d ⟶ a) (e : p.obj d = U), p.map δ = eqToHom e ≫ f := by
  obtain ⟨d, δ, hδ⟩ := IsFiberedInGroupoids.exists_lift (p := p) f
  exact ⟨d, δ, IsHomLift.domain_eq p f δ, by simpa using IsHomLift.fac' p f δ⟩

variable {a b : 𝒳} {R : Sieve (p.obj a).left}

/-- A scheme mapping to `T` through a covering sieve, as mapped to the member given by the map. -/
def toMember {U T : Over B} {R : Sieve T.left} (f : U ⟶ T) (hf : R f.left) :
    U ⟶ member (SieveDescent.obj f.left hf) :=
  Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w f))

/-- The map to the member lies over the given map. -/
theorem toMember_memberι {U T : Over B} {R : Sieve T.left} (f : U ⟶ T) (hf : R f.left) :
    toMember f hf ≫ memberι _ = f :=
  Over.OverMorphism.ext (Category.id_comp _)

/-- A covering sieve of the scheme below `T`, restricted to `U`, covers `U` over the base. -/
theorem pullback_overEquiv_symm_mem {J : GrothendieckTopology Scheme.{u}} {U T : Over B}
    (f : U ⟶ T) {R : Sieve T.left} (hR : R ∈ J T.left) :
    ((Sieve.overEquiv T).symm R).pullback f ∈ J.over B U :=
  (J.over B).pullback_stable f
    (by rwa [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply])

/-- A pair of maps to `a` and `b` over a member `i` of a sieve that is universal among such
pairs. -/
def IsUniversalOver (p : 𝒳 ⥤ Over B) (h : p.obj a = p.obj b) {R : Sieve (p.obj a).left}
    (i : R.arrows.category) {c : 𝒳} (φ : c ⟶ a) (ψ : c ⟶ b) (q : p.obj c ⟶ member i) : Prop :=
  ∀ (c' : 𝒳) (φ' : c' ⟶ a) (ψ' : c' ⟶ b) (v : p.obj c' ⟶ member i),
    v ≫ memberι i = p.map φ' → p.map φ' ≫ eqToHom h = p.map ψ' →
      ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' ∧ p.map χ ≫ q = v

variable (h : p.obj a = p.obj b) {c : R.arrows.category → 𝒳} {φ : ∀ i, c i ⟶ a}
  {ψ : ∀ i, c i ⟶ b} {q : ∀ i, p.obj (c i) ⟶ member i}
  (hq : ∀ i, q i ≫ memberι i = p.map (φ i))
  (he : ∀ i, p.map (φ i) ≫ eqToHom h = p.map (ψ i))
  (hu : ∀ i, IsUniversalOver p h i (φ i) (ψ i) (q i))

include hq he hu in
set_option backward.isDefEq.respectTransparency.types false in
/-- Universal pairs over the members descend to an object over an affine scheme over the base. -/
theorem exists_descended_pair (hR : R ∈ Scheme.fppfTopology (p.obj a).left)
    (haff : ∀ i, IsAffineHom (q i).left) :
    ∃ (c₀ : 𝒳) (φ₀ : c₀ ⟶ a) (α : ∀ i, c i ⟶ c₀),
      IsAffineHom (p.map φ₀).left ∧
        (∀ i, IsPullback (p.map (α i)) (q i) (p.map φ₀) (memberι i)) ∧
        (∀ i, α i ≫ φ₀ = φ i) ∧
        ∀ {i j : R.arrows.category} (u : i ⟶ j),
          ∃ κ : c i ⟶ c j, κ ≫ ψ j = ψ i ∧ κ ≫ α j = α i ∧ p.map κ ≫ q j = q i ≫ memberMap u := by
  have hmap : ∀ {i j : R.arrows.category} (u : i ⟶ j), ∃! χ : c i ⟶ c j,
      χ ≫ φ j = φ i ∧ χ ≫ ψ j = ψ i ∧ p.map χ ≫ q j = q i ≫ memberMap u := fun {i j} u ↦
    hu j (c i) (φ i) (ψ i) _ (by rw [Category.assoc, memberMap_memberι, hq]) (he i)
  let χ {i j : R.arrows.category} (u : i ⟶ j) := (hmap u).exists.choose
  have hχ : ∀ {i j : R.arrows.category} (u : i ⟶ j), χ u ≫ φ j = φ i ∧ χ u ≫ ψ j = ψ i ∧
      p.map (χ u) ≫ q j = q i ≫ memberMap u := fun u ↦ (hmap u).exists.choose_spec
  have hχid : ∀ i, χ (𝟙 i) = 𝟙 (c i) := fun i ↦ (hmap (𝟙 i)).unique (hχ _)
    ⟨Category.id_comp _, Category.id_comp _, Over.OverMorphism.ext (by simp)⟩
  have hχcomp : ∀ {i j l : R.arrows.category} (u : i ⟶ j) (v : j ⟶ l),
      χ (u ≫ v) = χ u ≫ χ v := fun {i j l} u v ↦ (hmap (u ≫ v)).unique (hχ _)
    ⟨by rw [Category.assoc, (hχ v).1, (hχ u).1], by rw [Category.assoc, (hχ v).2.1, (hχ u).2.1],
      by rw [p.map_comp, Category.assoc, (hχ v).2.2, reassoc_of% (hχ u).2.2]
         exact congrArg (q i ≫ ·) (Over.OverMorphism.ext rfl)⟩
  let F : R.arrows.category ⥤ Scheme.{u} :=
    { obj := fun i ↦ (p.obj (c i)).left
      map := fun u ↦ (p.map (χ u)).left
      map_id := fun i ↦ by rw [hχid, p.map_id]; rfl
      map_comp := fun u v ↦ by rw [hχcomp, p.map_comp]; rfl }
  let P : F ⟶ R.arrows.diagram :=
    { app := fun i ↦ (q i).left
      naturality := fun i j u ↦ congrArg (fun f ↦ f.left) (hχ u).2.2 }
  have hP : P.Equifibered := fun i j u ↦ by
    have hsq : IsPullback (p.map (χ u)) (q i) (q j) (memberMap u) := by
      refine ⟨⟨(hχ u).2.2⟩, ⟨?_⟩⟩
      have hex : ∀ s : PullbackCone (q j) (memberMap u),
          ∃! n : s.pt ⟶ p.obj (c i), n ≫ p.map (χ u) = s.fst ∧ n ≫ q i = s.snd := fun s ↦ by
        obtain ⟨d, δ, hd, hδ⟩ := exists_lift_eq (p := p) (c j) s.fst
        have hv : p.map δ ≫ q j = (eqToHom hd ≫ s.snd) ≫ memberMap u := by
          rw [hδ, Category.assoc, s.condition, Category.assoc]
        obtain ⟨θ, ⟨hθ₁, hθ₂, hθ₃⟩, hθ'⟩ := hu i d (δ ≫ φ j) (δ ≫ ψ j) (eqToHom hd ≫ s.snd)
          (by rw [p.map_comp, ← hq j, reassoc_of% hv, memberMap_memberι, Category.assoc])
          (by rw [p.map_comp, Category.assoc, he, p.map_comp])
        have hθχ : θ ≫ χ u = δ := (hu j d (δ ≫ φ j) (δ ≫ ψ j) _
          (by rw [p.map_comp, ← hq j, Category.assoc])
          (by rw [p.map_comp, Category.assoc, he, p.map_comp])).unique
          ⟨by rw [Category.assoc, (hχ u).1, hθ₁], by rw [Category.assoc, (hχ u).2.1, hθ₂],
            by rw [p.map_comp, Category.assoc, (hχ u).2.2, reassoc_of% hθ₃, hv, Category.assoc]⟩
          ⟨rfl, rfl, rfl⟩
        refine ⟨eqToHom hd.symm ≫ p.map θ, ⟨?_, ?_⟩, fun n hn ↦ ?_⟩
        · rw [Category.assoc, ← p.map_comp, hθχ, hδ, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
        · rw [Category.assoc, hθ₃, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · obtain ⟨θ', hθn, hθc⟩ := exists_lift_of_fibered (p := p) (χ u) δ (eqToHom hd ≫ n)
            (by rw [Category.assoc, hn.1, hδ])
          rw [← hθ' θ' ⟨by rw [← (hχ u).1, reassoc_of% hθc],
            by rw [← (hχ u).2.1, reassoc_of% hθc],
            by rw [hθn, Category.assoc, hn.2]⟩, hθn, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
      choose n hn hn' using hex
      exact PullbackCone.IsLimit.mk _ n (fun s ↦ (hn s).1) (fun s ↦ (hn s).2)
        fun s m h₁ h₂ ↦ hn' s m ⟨h₁, h₂⟩
    exact hsq.map (Over.forget B)
  have : ∀ i, IsAffineHom (component P i) := haff
  obtain ⟨S⟩ := exists_solution hP hR
  let W : Over B := Over.mk (S.proj ≫ (p.obj a).hom)
  let π : W ⟶ p.obj a := Over.homMk S.proj rfl
  let z (i : R.arrows.category) : p.obj (c i) ⟶ W :=
    Over.homMk (S.map i i.obj.hom (Category.comp_id _)) (by
      change _ ≫ S.proj ≫ (p.obj a).hom = _
      rw [← Category.assoc, (S.isPullback i i.obj.hom (Category.comp_id _)).w]
      exact (Category.assoc _ _ _).trans (Over.w (q i)))
  have hz : ∀ i, IsPullback (z i) (q i) π (memberι i) := fun i ↦
    IsPullback.of_map (Over.forget B) (Over.OverMorphism.ext
      (S.isPullback i i.obj.hom (Category.comp_id _)).w)
      (S.isPullback i i.obj.hom (Category.comp_id _))
  have hzχ : ∀ {i j : R.arrows.category} (u : i ⟶ j), p.map (χ u) ≫ z j = z i := fun u ↦
    Over.OverMorphism.ext ((S.map_comp u _ _).trans (S.map_congr (Over.w u.hom) _ _))
  obtain ⟨c₀, φ₀, hc₀, hφ₀⟩ := exists_lift_eq (p := p) a π
  have haff₀ : IsAffineHom (p.map φ₀).left := by
    rw [hφ₀]
    exact MorphismProperty.comp_mem _ _ _
      (have : IsIso (eqToHom hc₀).left := inferInstanceAs (IsIso ((Over.forget B).map _))
       inferInstance) S.isAffineHom
  let z₀ (i : R.arrows.category) : p.obj (c i) ⟶ p.obj c₀ := z i ≫ eqToHom hc₀.symm
  have hz₀ : ∀ i, IsPullback (z₀ i) (q i) (p.map φ₀) (memberι i) := fun i ↦
    (hz i).of_iso (Iso.refl _) (eqToIso hc₀.symm) (Iso.refl _) (Iso.refl _) (by simp [z₀])
      (by simp) (by simp [hφ₀]) (by simp)
  have hlift : ∀ i, ∃ α : c i ⟶ c₀, p.map α = z₀ i ∧ α ≫ φ₀ = φ i := fun i ↦
    exists_lift_of_fibered (p := p) φ₀ (φ i) _ (by rw [(hz₀ i).w, hq])
  choose α hα hαφ using hlift
  have hαχ : ∀ {i j : R.arrows.category} (u : i ⟶ j), χ u ≫ α j = α i := fun {i j} u ↦
    hom_ext_of_fibered (p := p) φ₀
      (by rw [p.map_comp, hα, hα]; simp [z₀, reassoc_of% hzχ u])
      (by rw [Category.assoc, hαφ, (hχ u).1, hαφ])
  exact ⟨c₀, φ₀, α, haff₀, fun i ↦ (hα i).symm ▸ hz₀ i, hαφ,
    fun u ↦ ⟨χ u, (hχ u).2.1, hαχ u, (hχ u).2.2⟩⟩

variable {c₀ : 𝒳} {φ₀ : c₀ ⟶ a} {α : ∀ i, c i ⟶ c₀}
  (hz₀ : ∀ i, IsPullback (p.map (α i)) (q i) (p.map φ₀) (memberι i))
  (hαφ : ∀ i, α i ≫ φ₀ = φ i)

include hq hz₀ hαφ in
/-- A map into the descended object over a member factors uniquely through the piece over it. -/
theorem existsUnique_factor (i : R.arrows.category) {d : 𝒳} (δ : d ⟶ c₀)
    (v : p.obj d ⟶ member i) (hv : v ≫ memberι i = p.map δ ≫ p.map φ₀) :
    ∃! θ : d ⟶ c i, θ ≫ α i = δ ∧ p.map θ ≫ q i = v := by
  obtain ⟨θ, hθ, hθφ⟩ := exists_lift_of_fibered (p := p) (φ i) (δ ≫ φ₀)
    ((hz₀ i).lift (p.map δ) v hv.symm) (by
      rw [← hq, IsPullback.lift_snd_assoc, hv, p.map_comp])
  refine ⟨θ, ⟨hom_ext_of_fibered (p := p) φ₀
    (by rw [p.map_comp, hθ, IsPullback.lift_fst]) (by rw [Category.assoc, hαφ, hθφ]),
    by rw [hθ, IsPullback.lift_snd]⟩, fun θ' hθ' ↦ ?_⟩
  refine hom_ext_of_fibered (p := p) (φ i) ((hz₀ i).hom_ext ?_ ?_)
    (by rw [hθφ, ← hαφ, reassoc_of% hθ'.1])
  · rw [← p.map_comp, hθ'.1, hθ, IsPullback.lift_fst]
  · rw [hθ'.2, hθ, IsPullback.lift_snd]

variable (hαχ : ∀ {i j : R.arrows.category} (u : i ⟶ j),
  ∃ κ : c i ⟶ c j, κ ≫ ψ j = ψ i ∧ κ ≫ α j = α i ∧ p.map κ ≫ q j = q i ≫ memberMap u)
  {J : GrothendieckTopology Scheme.{u}}

include hq he hz₀ hαφ hαχ in
set_option backward.isDefEq.respectTransparency.types false in
/-- The maps to the second object glue to one from the descended object. -/
theorem exists_descended_hom (hm : p.GluesHom (J.over B)) (hR : R ∈ J (p.obj a).left) :
    ∃ ψ₀ : c₀ ⟶ b, p.map ψ₀ = p.map φ₀ ≫ eqToHom h ∧ ∀ i, α i ≫ ψ₀ = ψ i := by
  have hfac := fun i d δ v hv ↦ existsUnique_factor (p := p) hq hz₀ hαφ i (d := d) δ v hv
  let R₀ : Sieve (p.obj c₀) := ((Sieve.overEquiv (p.obj a)).symm R).pullback (p.map φ₀)
  have hR₀ : R₀ ∈ J.over B (p.obj c₀) := pullback_overEquiv_symm_mem _ hR
  have hfac' : ∀ (d : 𝒳) (δ : d ⟶ c₀) (hδ : R₀ (p.map δ)),
      ∃! θ : d ⟶ c (SieveDescent.obj (p.map δ ≫ p.map φ₀).left hδ),
        θ ≫ α _ = δ ∧ p.map θ ≫ q _ = toMember (p.map δ ≫ p.map φ₀) hδ :=
    fun d δ hδ ↦ hfac _ d δ _ (toMember_memberι _ _)
  let θ (d : 𝒳) (δ : d ⟶ c₀) (hδ : R₀ (p.map δ)) := (hfac' d δ hδ).exists.choose
  have hθ : ∀ (d : 𝒳) (δ : d ⟶ c₀) (hδ : R₀ (p.map δ)),
      θ d δ hδ ≫ α _ = δ ∧ p.map (θ d δ hδ) ≫ q _ = toMember (p.map δ ≫ p.map φ₀) hδ :=
    fun d δ hδ ↦ (hfac' d δ hδ).exists.choose_spec
  have hθψ : ∀ (i : R.arrows.category) (d : 𝒳) (δ : d ⟶ c₀) (hδ : R₀ (p.map δ))
      (η : d ⟶ c i), η ≫ α i = δ → θ d δ hδ ≫ ψ _ = η ≫ ψ i := by
    intro i d δ hδ η hη
    let w : SieveDescent.obj (R := R) (p.map δ ≫ p.map φ₀).left hδ ⟶ i :=
      SieveDescent.homMk (p.map η ≫ q i).left (by
        change (p.map η ≫ q i ≫ memberι i).left = _
        rw [hq, ← hαφ, p.map_comp, ← Category.assoc, ← p.map_comp, hη]
        rfl)
    obtain ⟨κ, hκψ, hκα, hκq⟩ := hαχ w
    have key : θ d δ hδ ≫ κ = η :=
      (hfac i d δ (p.map η ≫ q i) (by rw [Category.assoc, hq, ← hαφ, p.map_comp,
        ← Category.assoc, ← p.map_comp, hη])).unique
        ⟨by rw [Category.assoc, hκα, (hθ d δ hδ).1], by
          rw [p.map_comp, Category.assoc, hκq, reassoc_of% (hθ d δ hδ).2]
          exact Over.OverMorphism.ext (Category.id_comp _)⟩
        ⟨hη, rfl⟩
    rw [← key, Category.assoc, hκψ]
  obtain ⟨ψ₀, ⟨hψ₀, hψ₀m⟩, -⟩ := hm (p.map φ₀ ≫ eqToHom h) R₀ hR₀
    (fun d δ hδ ↦ θ d δ hδ ≫ ψ _)
    (fun d δ hδ ↦ by
      rw [p.map_comp, ← he, ← hαφ, p.map_comp, ← Category.assoc, ← Category.assoc,
        ← p.map_comp, (hθ d δ hδ).1, Category.assoc])
    (fun d d' κ δ hδ ↦ by
      rw [← Category.assoc]
      exact (hθψ _ _ _ _ (κ ≫ θ d δ hδ) (by rw [Category.assoc, (hθ d δ hδ).1])).symm)
  have hαψ : ∀ i, α i ≫ ψ₀ = ψ i := fun i ↦ by
    have hi : R₀ (p.map (α i)) := by
      change R ((p.map (α i) ≫ p.map φ₀).left)
      rw [← p.map_comp, hαφ, ← hq]
      exact R.downward_closed i.property _
    rw [hψ₀m (c i) (α i) hi, hθψ i _ _ hi (𝟙 _) (Category.id_comp _), Category.id_comp]
  exact ⟨ψ₀, hψ₀, hαψ⟩

variable {ψ₀ : c₀ ⟶ b} (hψ₀ : p.map ψ₀ = p.map φ₀ ≫ eqToHom h)
  (hαψ : ∀ i, α i ≫ ψ₀ = ψ i)

include hq hu hz₀ hαφ hαχ hψ₀ hαψ in
set_option backward.isDefEq.respectTransparency.types false in
/-- The descended pair is universal. -/
theorem existsUnique_lift_descended (hJ : J ≤ Scheme.fppfTopology) (hm : p.GluesHom (J.over B))
    (hR : R ∈ J (p.obj a).left) (c' : 𝒳) (φ' : c' ⟶ a) (ψ' : c' ⟶ b)
    (hc' : p.map φ' ≫ eqToHom h = p.map ψ') :
    ∃! χ : c' ⟶ c₀, χ ≫ φ₀ = φ' ∧ χ ≫ ψ₀ = ψ' := by
  have hfac := fun i d δ v hv ↦ existsUnique_factor (p := p) hq hz₀ hαφ i (d := d) δ v hv
  let v := p.map φ'
  let Z (i : R.arrows.category) : Over B := Limits.pullback v (memberι i)
  have hZ : ∀ i : R.arrows.category, IsPullback (pullback.fst v (memberι i)) (pullback.snd _ _) v (memberι i) :=
    fun i ↦ IsPullback.of_hasPullback _ _
  have hd : ∀ i, ∃ (d : 𝒳) (δ : d ⟶ c') (e : p.obj d = Z i),
      p.map δ = eqToHom e ≫ pullback.fst v (memberι i) := fun i ↦ exists_lift_eq c' _
  choose d δ hd hδ using hd
  have hη : ∀ i, ∃! η : d i ⟶ c i, η ≫ φ i = δ i ≫ φ' ∧ η ≫ ψ i = δ i ≫ ψ' ∧
      p.map η ≫ q i = eqToHom (hd i) ≫ pullback.snd _ _ := fun i ↦
    hu i _ _ _ _ (by rw [p.map_comp, hδ, Category.assoc, Category.assoc, ← pullback.condition])
      (by rw [p.map_comp, Category.assoc, hc', p.map_comp])
  choose η hη hηu using hη
  obtain ⟨n, hn, -⟩ := existsUnique_glue (hJ _ hR) v hZ
    (fun i ↦ eqToHom (hd i).symm ≫ p.map (η i) ≫ p.map (α i)) fun {i j} u k hk₁ hk₂ ↦ by
      obtain ⟨κ, hκ, hκδ⟩ := exists_lift_of_fibered (p := p) (δ j) (δ i)
        (eqToHom (hd i) ≫ k ≫ eqToHom (hd j).symm) (by rw [hδ, hδ]; simp [hk₁])
      obtain ⟨χu, hχψ, hχα, hχq⟩ := hαχ u
      have hχφ : χu ≫ φ j = φ i := by rw [← hαφ, reassoc_of% hχα, hαφ]
      have e : κ ≫ η j = η i ≫ χu := (hu j (d i) (δ i ≫ φ') (δ i ≫ ψ')
          (eqToHom (hd i) ≫ pullback.snd _ _ ≫ memberMap u) (by
            rw [Category.assoc, Category.assoc, memberMap_memberι, p.map_comp, hδ, Category.assoc,
              ← pullback.condition])
          (by rw [p.map_comp, Category.assoc, hc', p.map_comp])).unique
        ⟨by rw [Category.assoc, (hη j).1, reassoc_of% hκδ],
          by rw [Category.assoc, (hη j).2.1, reassoc_of% hκδ],
          by rw [p.map_comp, Category.assoc, (hη j).2.2, hκ]; simp [hk₂]⟩
        ⟨by rw [Category.assoc, hχφ, (hη i).1],
          by rw [Category.assoc, hχψ, (hη i).2.1],
          by rw [p.map_comp, Category.assoc, hχq, reassoc_of% (hη i).2.2]⟩
      have : k ≫ eqToHom (hd j).symm = eqToHom (hd i).symm ≫ p.map κ := by simp [hκ]
      rw [reassoc_of% this, ← p.map_comp_assoc, e, p.map_comp, Category.assoc, ← p.map_comp,
        hχα]
  have hnv : n ≫ p.map φ₀ = v := hom_ext_of_isPullback (hJ _ hR) v hZ fun i ↦ by
    rw [reassoc_of% hn i, (hz₀ i).w, reassoc_of% (hη i).2.2, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, ← pullback.condition]
  obtain ⟨ζ, hζ, hζφ⟩ := exists_lift_of_fibered (p := p) φ₀ φ' n hnv
  have hζη : ∀ i, δ i ≫ ζ = η i ≫ α i := fun i ↦ hom_ext_of_fibered (p := p) φ₀
    (by rw [p.map_comp, p.map_comp, hζ, hδ, Category.assoc, hn i]; simp)
    (by rw [Category.assoc, hζφ, Category.assoc, hαφ, (hη i).1])
  have hglue : ∀ m m' : c' ⟶ b, p.map m = p.map m' → (∀ i, δ i ≫ m = δ i ≫ m') → m = m' := by
    intro m m' hmm hi
    let R' : Sieve (p.obj c') := ((Sieve.overEquiv (p.obj a)).symm R).pullback v
    have hR' : R' ∈ J.over B (p.obj c') := pullback_overEquiv_symm_mem _ hR
    obtain ⟨N, -, hN⟩ := hm (p.map m) R' hR' (fun e ε _ ↦ ε ≫ m) (fun e ε _ ↦ p.map_comp _ _)
      (fun _ _ _ _ _ ↦ (Category.assoc _ _ _).symm)
    refine (hN m ⟨rfl, fun e ε _ ↦ rfl⟩).trans (hN m' ⟨hmm.symm, fun e ε he ↦ ?_⟩).symm
    let i : R.arrows.category := SieveDescent.obj (p.map ε ≫ v).left he
    obtain ⟨κ, -, hκ⟩ := exists_lift_of_fibered (p := p) (δ i) ε
      ((hZ i).lift (p.map ε) (toMember (p.map ε ≫ v) he) (toMember_memberι _ _).symm ≫ eqToHom (hd i).symm)
      (by rw [hδ]; simp)
    rw [← hκ, Category.assoc, Category.assoc, hi]
  refine ⟨ζ, ⟨hζφ, hglue _ _ ?_ fun i ↦ ?_⟩, fun ζ' hζ' ↦ ?_⟩
  · rw [p.map_comp, hψ₀, ← Category.assoc, ← p.map_comp, hζφ, hc']
  · rw [← Category.assoc, hζη, Category.assoc, hαψ, (hη i).2.1]
  · have key : ∀ i, δ i ≫ ζ' = η i ≫ α i := fun i ↦ by
      obtain ⟨θ', ⟨h₁, h₂⟩, -⟩ := hfac i _ (δ i ≫ ζ') (eqToHom (hd i) ≫ pullback.snd _ _) (by
        rw [Category.assoc, ← pullback.condition, p.map_comp, Category.assoc, ← p.map_comp,
          hζ'.1, hδ, Category.assoc])
      rw [← h₁, hηu i θ' ⟨by rw [← hαφ, reassoc_of% h₁, hζ'.1],
        by rw [← hαψ, reassoc_of% h₁, hζ'.2], h₂⟩]
    refine hom_ext_of_fibered (p := p) φ₀ (hom_ext_of_isPullback (hJ _ hR) v hZ fun i ↦ ?_)
      (hζ'.1.trans hζφ.symm)
    have := congrArg p.map ((key i).trans (hζη i).symm)
    rw [p.map_comp, p.map_comp, hδ] at this
    exact (cancel_epi (eqToHom (hd i))).1 (by simpa using this)

set_option backward.isDefEq.respectTransparency.types false in
/-- **Representability of isomorphisms is local for the fppf topology**, and for the coarser ones,
for affine schemes. -/
theorem exists_universalPair_of_local {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fppfTopology) (hm : p.GluesHom (J.over B)) (hR : R ∈ J (p.obj a).left)
    (hloc : ∀ i : R.arrows.category, ∃ (c : 𝒳) (φ : c ⟶ a) (ψ : c ⟶ b)
      (q : p.obj c ⟶ member i),
      q ≫ memberι i = p.map φ ∧ p.map φ ≫ eqToHom h = p.map ψ ∧ IsAffineHom q.left ∧
        IsUniversalOver p h i φ ψ q) :
    ∃ (c : 𝒳) (φ : c ⟶ a) (ψ : c ⟶ b), p.map φ ≫ eqToHom h = p.map ψ ∧
      IsAffineHom (p.map φ).left ∧
      ∀ (c' : 𝒳) (φ' : c' ⟶ a) (ψ' : c' ⟶ b), p.map φ' ≫ eqToHom h = p.map ψ' →
        ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' := by
  choose c φ ψ q hq he haff hu using hloc
  obtain ⟨c₀, φ₀, α, haff₀, hz₀, hαφ, hαχ⟩ := exists_descended_pair h hq he hu (hJ _ hR) haff
  obtain ⟨ψ₀, hψ₀, hαψ⟩ := exists_descended_hom h hq he hz₀ hαφ hαχ hm hR
  exact ⟨c₀, φ₀, ψ₀, hψ₀.symm, haff₀,
    existsUnique_lift_descended h hq hu hz₀ hαφ hαχ hψ₀ hαψ hJ hm hR⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A category in which maps glue along fppf coverings, presented by an object over the final
scheme through affine fppf maps, has affine diagonal. -/
theorem hasSchematicDiagonal_isAffineHom_of_atlas
    (hm : p.GluesHom (Scheme.fppfTopology.over B)) {x : 𝒳} (hx : IsTerminal (p.obj x))
    (hat : p.IsSchematicAt
      (@IsAffineHom ⊓ (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)) x) :
    p.HasSchematicDiagonal @IsAffineHom := by
  intro a b h
  obtain ⟨c, φb, ψb, -, -, ⟨hs, hf⟩, hlfp⟩ := hat b
  let g : p.obj c ⟶ p.obj a := p.map ψb ≫ eqToHom h.symm
  have : IsIso (eqToHom h.symm).left := inferInstanceAs (IsIso ((Over.forget B).map _))
  have : Surjective g.left := inferInstanceAs (Surjective (_ ≫ (eqToHom h.symm).left))
  have : Flat g.left := inferInstanceAs (Flat (_ ≫ (eqToHom h.symm).left))
  have : LocallyOfFinitePresentation g.left :=
    inferInstanceAs (LocallyOfFinitePresentation (_ ≫ (eqToHom h.symm).left))
  refine exists_universalPair_of_local h le_rfl hm (R := Sieve.generate (Presieve.singleton g.left))
    (Precoverage.generate_mem_toGrothendieck g.left.singleton_mem_fppfPrecoverage) fun i ↦ ?_
  obtain ⟨Y, l, k, ⟨⟩, hl⟩ := i.property
  let l' : member i ⟶ p.obj c := Over.homMk l (by
    change l ≫ _ = i.obj.hom ≫ _
    rw [← hl, Category.assoc]
    exact congrArg (l ≫ ·) (Over.w g).symm)
  have hl' : l' ≫ g = memberι i := Over.OverMorphism.ext hl
  -- `b` and its presentation over the member, and `a` over the member
  obtain ⟨d, ε, hd, hε⟩ := exists_lift_eq (p := p) c l'
  obtain ⟨a', ι, ha, hι⟩ := exists_lift_eq (p := p) a (memberι i)
  have hγ : p.map (ε ≫ ψb) ≫ eqToHom h.symm = eqToHom hd ≫ memberι i := by
    rw [p.map_comp, hε, ← hl']
    simp [g]
  obtain ⟨e, φ₁, ψ₁, ⟨hlim⟩, haff, -⟩ := hat a'
  obtain ⟨σ, hσ, hσβ⟩ := exists_lift_of_fibered (p := p) (ε ≫ φb) φ₁
    (p.map ψ₁ ≫ eqToHom (ha.trans hd.symm)) (hx.hom_ext _ _)
  refine ⟨e, ψ₁ ≫ ι, σ ≫ ε ≫ ψb, p.map ψ₁ ≫ eqToHom ha, ?_, ?_, ?_, ?_⟩
  · rw [p.map_comp, hι, Category.assoc]
  · rw [← cancel_mono (eqToHom h.symm), Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, p.map_comp σ, Category.assoc, hγ, hσ, p.map_comp, hι]
    simp
  · have : IsIso (eqToHom ha).left := inferInstanceAs (IsIso ((Over.forget B).map _))
    exact MorphismProperty.comp_mem _ _ _ haff inferInstance
  intro c' φ' ψ' v hv hc'
  obtain ⟨ρ, hρ, hρι⟩ := exists_lift_of_fibered (p := p) ι φ' (v ≫ eqToHom ha.symm)
    (by rw [hι]; simp [hv])
  obtain ⟨τ, hτ, hτγ⟩ := exists_lift_of_fibered (p := p) (ε ≫ ψb) ψ' (v ≫ eqToHom hd.symm)
    (by
      rw [← cancel_mono (eqToHom h.symm), Category.assoc, Category.assoc, hγ, ← hc']
      simp [hv])
  obtain ⟨θ, hθ₁, hθ₂⟩ := BinaryFan.IsLimit.lift' hlim (τ ≫ ε ≫ φb) ρ
  change θ ≫ φ₁ = _ at hθ₁
  change θ ≫ ψ₁ = _ at hθ₂
  have hθσ : θ ≫ σ = τ := by
    refine hom_ext_of_fibered (p := p) (ε ≫ φb) ?_ (by rw [Category.assoc, hσβ, hθ₁])
    rw [p.map_comp, hσ, ← Category.assoc, ← p.map_comp, hθ₂, hρ, hτ]
    simp
  refine ⟨θ, ⟨by rw [reassoc_of% hθ₂, hρι], by rw [reassoc_of% hθσ, hτγ],
    by rw [← Category.assoc, ← p.map_comp, hθ₂, hρ]; simp⟩, fun θ' ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  have e₁ : θ' ≫ ψ₁ = ρ := hom_ext_of_fibered (p := p) ι
    (by rw [hρ, ← h₃, p.map_comp]; simp) (by rw [Category.assoc, h₁, hρι])
  have e₂ : θ' ≫ σ = τ := hom_ext_of_fibered (p := p) (ε ≫ ψb)
    (by rw [hτ, ← h₃, p.map_comp, hσ]; simp) (by rw [Category.assoc, h₂, hτγ])
  refine BinaryFan.IsLimit.hom_ext hlim ?_ (e₁.trans hθ₂.symm)
  change θ' ≫ φ₁ = θ ≫ φ₁
  rw [← hσβ, reassoc_of% e₂, reassoc_of% hθσ]

end CategoryTheory.Functor
