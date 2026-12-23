import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Endomorphism

/-!
# The algebraic group of automorphisms of a point of a stack

The objects over a rational point of a category fibred in groupoids are its pullbacks to all
schemes, so an algebraic group with a natural isomorphism of its points with the automorphisms of
these objects is determined by the point. A group that acts simply transitively on the maps to the
point is such a group.

## Main results

* `CategoryTheory.Functor.nonempty_hopfIso`: two such groups are isomorphic.
* `CategoryTheory.Functor.exists_equiv_of_simplyTransitive`: the criterion.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open CategoryTheory.Functor.IsFiberedInGroupoids
open scoped MonObj TensorProduct

namespace CategoryTheory.Functor

variable {k : Type u} [Field k] {𝒳 : Type w} [Category.{v} 𝒳]
  {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} {x : 𝒳} [IsIso (p.obj x).hom]

/-- A scheme over `k` has one map to the scheme beneath a rational point. -/
theorem hom_ext_point {T : Over (Spec (CommRingCat.of k))} (u u' : T ⟶ p.obj x) : u = u' :=
  Over.OverMorphism.ext ((cancel_mono (p.obj x).hom).1 ((Over.w u).trans (Over.w u').symm))

variable [p.IsFiberedInGroupoids]

variable (p x) in
/-- The objects over a rational point are its pullbacks to the schemes over `k`. -/
theorem isEquivalence_overPoint : (Over.forget x ⋙ p).IsEquivalence where
  faithful := ⟨fun {a b} f f' h ↦ Over.OverMorphism.ext
    (hom_ext (p := p) b.hom h ((Over.w f).trans (Over.w f').symm))⟩
  full := ⟨fun {a b} u ↦ by
    obtain ⟨χ, ⟨h, hχ⟩, -⟩ := existsUnique_lift (p := p) b.hom a.hom u (hom_ext_point _ _)
    exact ⟨Over.homMk χ hχ, h⟩⟩
  essSurj := ⟨fun T ↦ by
    let u : T ⟶ p.obj x := Over.homMk (T.hom ≫ CategoryTheory.inv (p.obj x).hom) (by simp)
    exact ⟨Over.mk (restrictMap p x u), ⟨eqToIso (restrict_obj p x u)⟩⟩⟩

section

variable {A A' : CommHopfAlgCat.{u} k}
  (e : ∀ a : Over x, (p.obj a.left ⟶ ((hopfSpec (.of k)).obj (op A)).X) ≃* (p.mapAut a.left).ker)
  (he : ∀ (a b : Over x) (f : a ⟶ b) (g : p.obj b.left ⟶ _),
    (e a (p.map f.left ≫ g)).1.hom ≫ f.left = f.left ≫ (e b g).1.hom)

include he

/-- **The algebraic group of automorphisms of a rational point is determined by the point.** -/
theorem nonempty_hopfIso
    (e' : ∀ a : Over x, (p.obj a.left ⟶ ((hopfSpec (.of k)).obj (op A')).X) ≃*
      (p.mapAut a.left).ker)
    (he' : ∀ (a b : Over x) (f : a ⟶ b) (g : p.obj b.left ⟶ _),
      (e' a (p.map f.left ≫ g)).1.hom ≫ f.left = f.left ≫ (e' b g).1.hom) :
    Nonempty (A ≅ A') := by
  have := isEquivalence_overPoint p x
  have hid {a : Over x} (σ : (p.mapAut a.left).ker) : p.map σ.1.hom = 𝟙 _ := congrArg Iso.hom σ.2
  let α : (Over.forget x ⋙ p).op ⋙ yonedaGrp.obj ((hopfSpec (.of k)).obj (op A)) ≅
      (Over.forget x ⋙ p).op ⋙ yonedaGrp.obj ((hopfSpec (.of k)).obj (op A')) :=
    NatIso.ofComponents (fun a ↦ ((e a.unop).trans (e' a.unop).symm).toGrpIso) fun {b a} f ↦ by
      ext g
      refine (e' a.unop).symm_apply_eq.2 (Subtype.ext (Iso.ext (hom_ext (p := p) f.unop.left
        ((hid _).trans (hid _).symm) ((he _ _ f.unop g).trans ((he' _ _ f.unop _).trans ?_).symm))))
      exact congrArg (fun σ ↦ f.unop.left ≫ σ.1.hom) ((e' b.unop).apply_symm_apply _)
  let i := yonedaGrpFullyFaithful.preimageIso
    ((Over.forget x ⋙ p).asEquivalence.op.congrLeft.fullyFaithfulInverse.preimageIso α)
  exact ⟨(hopfSpec.fullyFaithful.preimageIso i).unop.symm⟩

end

/-- **A group that acts simply transitively on the maps to a rational point**, compatibly with
composition, is its group of automorphisms. -/
theorem exists_equiv_of_simplyTransitive {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (act : ∀ {a : 𝒳}, (p.obj a ⟶ G) → (a ⟶ x) → (a ⟶ x))
    (act_mul : ∀ {a : 𝒳} (g h : p.obj a ⟶ G) (m : a ⟶ x), act (g * h) m = act g (act h m))
    (comp_act : ∀ {a b : 𝒳} (f : a ⟶ b) (g : p.obj b ⟶ G) (m : b ⟶ x),
      f ≫ act g m = act (p.map f ≫ g) (f ≫ m))
    (existsUnique_act : ∀ {a : 𝒳} (m m' : a ⟶ x), ∃! g : p.obj a ⟶ G, act g m = m') :
    ∃ e : ∀ a : Over x, (p.obj a.left ⟶ G) ≃* (p.mapAut a.left).ker,
      ∀ (a b : Over x) (f : a ⟶ b) (g : p.obj b.left ⟶ G),
        (e a (p.map f.left ≫ g)).1.hom ≫ f.left = f.left ≫ (e b g).1.hom := by
  have hid {a : Over x} (σ : (p.mapAut a.left).ker) : p.map σ.1.hom = 𝟙 _ := congrArg Iso.hom σ.2
  choose c hc hcu using fun (a : Over x) (σ : (p.mapAut a.left).ker) ↦
    existsUnique_act a.hom (σ.1.hom ≫ a.hom)
  have hmul (a : Over x) (σ τ : (p.mapAut a.left).ker) : c a (σ * τ) = c a σ * c a τ := by
    have h := comp_act τ.1.hom (c a σ) a.hom
    rw [hid, Category.id_comp, hc, ← hc a τ, ← act_mul] at h
    exact (hcu a _ _ (h.symm.trans (Category.assoc _ _ _).symm)).symm
  have hbij (a : Over x) : Function.Bijective (c a) := by
    refine ⟨fun σ τ h ↦ Subtype.ext (Iso.ext (hom_ext (p := p) a.hom ((hid σ).trans (hid τ).symm)
      ((hc a σ).symm.trans ((congrArg (act · a.hom) h).trans (hc a τ))))), fun g ↦ ?_⟩
    obtain ⟨s, ⟨hs, hsm⟩, -⟩ := existsUnique_lift (p := p) a.hom (act g a.hom) (𝟙 _)
      (hom_ext_point _ _)
    have : IsIso (p.map s) := hs ▸ inferInstance
    have := isIso_of_isIso_map (p := p) s
    exact ⟨⟨asIso s, MonoidHom.mem_ker.2 (Iso.ext hs)⟩, (hcu a _ _ hsm.symm).symm⟩
  let e (a : Over x) := MulEquiv.ofBijective (MonoidHom.mk' (c a) (hmul a)) (hbij a)
  refine ⟨fun a ↦ (e a).symm, fun a b f g ↦ hom_ext (p := p) b.hom ?_ ?_⟩
  · rw [p.map_comp, p.map_comp, hid, hid, Category.id_comp, Category.comp_id]
  have ha : c a ((e a).symm (p.map f.left ≫ g)) = p.map f.left ≫ g := (e a).apply_symm_apply _
  have hb : c b ((e b).symm g) = g := (e b).apply_symm_apply g
  rw [Category.assoc, Over.w, ← hc, ha, Category.assoc, ← hc, hb, comp_act, Over.w]

end CategoryTheory.Functor
