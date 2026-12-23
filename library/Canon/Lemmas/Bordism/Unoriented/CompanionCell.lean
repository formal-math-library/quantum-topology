/-
Bordisms attached to diffeomorphisms, and the 2-cells attached to squares of diffeomorphisms.
-/
import Canon.Bordism.Unoriented.SquareCell

/-!
# The cells of squares of diffeomorphisms

A diffeomorphism `φ : X ≃ Y` of closed manifolds gives the 1-morphism `companion φ` of the
bordism bicategory, the cylinder over `X` with outgoing end read through `φ`.  An isomorphism `p`
from a bordism `f` onto a bordism `g` which carries the ends through `φ` and `ψ` gives a
2-isomorphism `cell p : f ≫ companion ψ ≅ companion φ ≫ g`.

These are defined in `Canon.Bordism.Unoriented.SquareCell`; here are their laws.

## Main results

* `companionComp_assoc`, `companionComp_refl_left`, `companionComp_refl_right`.
* `cell_refl`, `cell_companion`, `cell_glue`, `cell_trans`, `cell_natural`.
-/

open scoped ContDiff
open Manifold (collarTwist collarTwist_apply collarTwist_of_notMem_range injective_shrunkCollar)
open CategoryTheory Bicategory
open Set Function

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

/-- Whiskering the source of an associated composite. -/
theorem whiskerRight_assocInv {B : Type*} [Bicategory B] {a b c d : B} {f f' : a ⟶ b} {g : b ⟶ c}
    {k : a ⟶ c} (u : f ⟶ f') (l : f' ≫ g ⟶ k) (h : c ⟶ d) :
    u ▷ (g ≫ h) ≫ (α_ f' g h).inv ≫ l ▷ h = (α_ f g h).inv ≫ (u ▷ g ≫ l) ▷ h := by
  simp

theorem whiskerRight_comp_comp {B : Type*} [Bicategory B] {a b c : B} {f₁ f₂ f₃ f₄ : a ⟶ b}
    {g : b ⟶ c} {k : a ⟶ c} (u : f₁ ⟶ f₂) (v : f₂ ⟶ f₃) (w : f₃ ⟶ f₄) (l : f₄ ≫ g ⟶ k) :
    u ▷ g ≫ (v ≫ w) ▷ g ≫ l = (u ≫ v) ▷ g ≫ w ▷ g ≫ l := by
  simp

theorem hom_inv_comp_cancel {C : Type*} [Category C] {a b c d : C} (e : a ≅ b) (u : a ⟶ c)
    (v : c ⟶ d) : e.hom ≫ (e.inv ≫ u) ≫ v = u ≫ v := by
  simp

theorem inv_comp_hom_inv_comp {C : Type*} [Category C] {a b c d e : C} (p : a ≅ b) (q : c ≅ d)
    (u : a ⟶ c) (v : c ⟶ e) :
    (p.inv ≫ u ≫ q.hom) ≫ q.inv ≫ v = p.inv ≫ u ≫ v := by
  simp

theorem conjugate_natural {C : Type*} [Category C] {a a' r r' s s' b b' : C} (K : a ≅ r)
    (K' : a' ≅ r') (P : r ≅ s) (P' : r' ≅ s') (L : b ≅ s) (L' : b' ≅ s') {u : a ⟶ a'}
    {R : r ⟶ r'} {v : b ⟶ b'} {V : s ⟶ s'} (hK : u ≫ K'.hom = K.hom ≫ R)
    (hL : v ≫ L'.hom = L.hom ≫ V) (h : R ≫ P'.hom = P.hom ≫ V) :
    u ≫ K'.hom ≫ P'.hom ≫ L'.inv = (K.hom ≫ P.hom ≫ L.inv) ≫ v := by
  have e : L.inv ≫ v = V ≫ L'.inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% hL, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [e, ← reassoc_of% h, reassoc_of% hK]

theorem inv_eq_of_hom_eq {B : Type*} [Bicategory B] {a b c d : B} {k : a ⟶ b}
    {f : b ⟶ c} {i : a ⟶ c} (g : c ⟶ d) (I : k ≫ f ≫ g ≅ i ≫ g) (I' : k ≫ f ≅ i)
    (h : I.hom = (α_ k f g).inv ≫ I'.hom ▷ g) : I.inv = I'.inv ▷ g ≫ (α_ k f g).hom := by
  rw [← cancel_epi I.hom, Iso.hom_inv_id, h]
  simp

/-- Two cells pasted along a common side, in terms of their parts. -/
theorem paste_glue {B : Type*} [Bicategory B] {a a' b b' c c' : B} {f : a ⟶ b} {g : b ⟶ c}
    {k : c ⟶ c'} {gr gi : b ⟶ c'} {kψ : b ⟶ b'} {g' : b' ⟶ c'} {fr fi : a ⟶ b'} {kφ : a ⟶ a'}
    {f' : a' ⟶ b'} (Og : g ≫ k ≅ gr) (Q : gr ≅ gi) (Ig : kψ ≫ g' ≅ gi) (Of : f ≫ kψ ≅ fr)
    (P : fr ≅ fi) (If : kφ ≫ f' ≅ fi) (S : fr ≫ g' ≅ f ≫ gi)
    (hs : f ◁ Ig.hom = (α_ f kψ g').inv ≫ Of.hom ▷ g' ≫ S.hom) :
    ((α_ f g k).hom ≫ f ◁ Og.hom) ≫ (f ◁ Q.hom ≫ S.inv ≫ P.hom ▷ g') ≫
        (If.inv ▷ g' ≫ (α_ kφ f' g').hom) =
      (α_ f g k).hom ≫ f ◁ (Og.hom ≫ Q.hom ≫ Ig.inv) ≫ (α_ f kψ g').inv ≫
        (Of.hom ≫ P.hom ≫ If.inv) ▷ g' ≫ (α_ kφ f' g').hom := by
  have e : S.inv = f ◁ Ig.inv ≫ (α_ f kψ g').inv ≫ Of.hom ▷ g' := by
    rw [← cancel_mono S.hom, Iso.inv_hom_id, Category.assoc, Category.assoc, ← hs,
      ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  rw [e]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- Two cells pasted along a common morphism, in terms of their parts. -/
theorem paste_trans {B : Type*} [Bicategory B] {a a' a'' b b' b'' : B} {f : a ⟶ b}
    {g : a' ⟶ b'} {h : a'' ⟶ b''} {c₁ : b ⟶ b'} {c₂ : b' ⟶ b''} {c : b ⟶ b''} {d₁ : a ⟶ a'}
    {d₂ : a' ⟶ a''} {d : a ⟶ a''} {fr gi : a ⟶ b'} {fc go gc : a ⟶ b''} {gr hi : a' ⟶ b''}
    {κ : c₁ ≫ c₂ ≅ c} {μ : d₁ ≫ d₂ ≅ d} {Oc : f ≫ c ≅ fc} {Of : f ≫ c₁ ≅ fr}
    {Or : fr ≫ c₂ ≅ fc} {Oi : gi ≫ c₂ ≅ go} {Og : g ≫ c₂ ≅ gr} {P : fr ⟶ gi}
    {If : d₁ ≫ g ≅ gi} {Igr : d₁ ≫ gr ≅ go} {Q : gr ⟶ hi} {Ih : d₂ ≫ h ≅ hi}
    {Iq : d₁ ≫ hi ≅ gc} {I : d ≫ h ≅ gc} {PQ : fc ⟶ gc} {P' : fc ⟶ go} {Q' : go ⟶ gc}
    (h₁ : f ◁ κ.hom ≫ Oc.hom = (α_ f c₁ c₂).inv ≫ Of.hom ▷ c₂ ≫ Or.hom)
    (h₂ : PQ = P' ≫ Q') (h₃ : P ▷ c₂ ≫ Oi.hom = Or.hom ≫ P')
    (h₄ : If.hom ▷ c₂ ≫ Oi.hom = (α_ d₁ g c₂).hom ≫ d₁ ◁ Og.hom ≫ Igr.hom)
    (h₅ : d₁ ◁ Q ≫ Iq.hom = Igr.hom ≫ Q')
    (h₆ : μ.hom ▷ h ≫ I.hom = (α_ d₁ d₂ h).hom ≫ d₁ ◁ Ih.hom ≫ Iq.hom) :
    f ◁ κ.hom ≫ Oc.hom ≫ PQ ≫ I.inv =
      (α_ f c₁ c₂).inv ≫ (Of.hom ≫ P ≫ If.inv) ▷ c₂ ≫ (α_ d₁ g c₂).hom ≫
        d₁ ◁ (Og.hom ≫ Q ≫ Ih.inv) ≫ (α_ d₁ d₂ h).inv ≫ μ.hom ▷ h := by
  rw [← cancel_mono I.hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [h₆, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc d₁ Ih.inv, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp, h₅, ← reassoc_of% h₄, ← comp_whiskerRight_assoc If.inv, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, reassoc_of% h₃, reassoc_of% h₁, h₂]

theorem comp_conjugate_inv {C : Type*} [Category C] {a b c d s : C} (K : a ≅ b) (I : c ≅ s)
    (K' : c ≅ d) {m : b ⟶ s} {e : b ⟶ d} {J : d ⟶ s} (hI : I.hom = K'.hom ≫ J)
    (hm : m = e ≫ J) : K.hom ≫ m ≫ I.inv = K.hom ≫ e ≫ K'.inv := by
  have hJ : J = K'.inv ≫ I.hom := by rw [hI, Iso.inv_hom_id_assoc]
  rw [hm, hJ]
  simp

theorem inv_hom_comp_cancel {C : Type*} [Category C] {a b c d : C} (e : a ≅ b) (u : b ⟶ c)
    (v : c ⟶ d) : e.inv ≫ (e.hom ≫ u) ≫ v = u ≫ v := by
  simp

/-- The twist along a collar does not change when the base of the collar is reindexed. -/
theorem collarTwist_comp_equiv {N N' W : Type*} {c : EuclideanHalfSpace 1 × N → W}
    (hinj : Injective c) (e : N' ≃ N) (s : ℝ → ℝ) (w : W) :
    collarTwist (fun q : EuclideanHalfSpace 1 × N' => c (q.1, e q.2)) s w =
      collarTwist c s w := by
  have hinj' : Injective fun q : EuclideanHalfSpace 1 × N' => c (q.1, e q.2) :=
    fun a b h => Prod.ext (congrArg Prod.fst (hinj h) :)
      (e.injective (congrArg Prod.snd (hinj h) :))
  by_cases hw : w ∈ range c
  · obtain ⟨⟨t, x⟩, rfl⟩ := hw
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (collarTwist_apply hinj' s (t, y)).trans (collarTwist_apply hinj s (t, e y)).symm
  · refine (collarTwist_of_notMem_range (fun h => hw ?_) s).trans
      (collarTwist_of_notMem_range hw s).symm
    obtain ⟨q, rfl⟩ := h
    exact ⟨_, rfl⟩

namespace CobBicat

variable {m : ℕ}

variable {X X' X'' Y Y' Y'' Z Z' : CobBicat m}

theorem mapCyl_refl (f : X ⟶ Y) : mapCyl (CollarDiffeo.refl f) = Iso.refl f :=
  Iso.ext (Class.ofDiffeo_refl f)

theorem mapCyl_trans {f g h : X ⟶ Y} (p : CollarDiffeo f g) (q : CollarDiffeo g h) :
    mapCyl (p.trans q) = mapCyl p ≪≫ mapCyl q :=
  Iso.ext (Class.vcomp_ofDiffeo p q).symm

theorem mapCyl_congr {f g : X ⟶ Y} {p q : CollarDiffeo f g} (h : ∀ x, p x = q x) :
    mapCyl p = mapCyl q := by
  rw [CollarDiffeo.ext h]

theorem mapCyl_trans_hom {f g h : X ⟶ Y} (p : CollarDiffeo f g) (q : CollarDiffeo g h) :
    (mapCyl p).hom ≫ (mapCyl q).hom = (mapCyl (p.trans q)).hom :=
  Class.vcomp_ofDiffeo p q

theorem relOut_mapCyl (g : Tight Y Y') {f f' : X ⟶ Y} (p : CollarDiffeo f f') :
    (relOut g).map (mapCyl p).hom = (mapCyl (X := X) (Y := Y') (p.relabelOut g)).hom :=
  Class.relabelOut_ofDiffeo p g

theorem relIn_mapCyl (e : Tight X' X) {f f' : X ⟶ Y} (p : CollarDiffeo f f') :
    (relIn e).map (mapCyl p).hom = (mapCyl (X := X') (Y := Y) (p.relabelIn e)).hom :=
  Class.relabelIn_ofDiffeo p e

theorem mapCyl_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (p : CollarDiffeo g g') :
    f ◁ (mapCyl p).hom = (mapCyl (X := X) (Y := Z) (glueDiffeo (CollarDiffeo.refl f) p)).hom :=
  (congrArg (fun c => Class.hglue c (Class.ofDiffeo p)) (Class.ofDiffeo_refl f).symm).trans
    (Class.hglue_ofDiffeo _ _)

theorem mapCyl_whiskerRight {f f' : X ⟶ Y} (p : CollarDiffeo f f') (g : Y ⟶ Z) :
    (mapCyl p).hom ▷ g = (mapCyl (X := X) (Y := Z) (glueDiffeo p (CollarDiffeo.refl g))).hom :=
  (congrArg (fun c => Class.hglue (Class.ofDiffeo p) c) (Class.ofDiffeo_refl g).symm).trans
    (Class.hglue_ofDiffeo _ _)

theorem relOut_whiskerLeft (h : Tight Z Z') (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') :
    (relOut h).map (f ◁ η) = f ◁ (relOut h).map η :=
  Class.relabelOut_hglue (Class.id f) η h

theorem relOut_whiskerRight (h : Tight Z Z') {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) :
    (relOut h).map (η ▷ g) = η ▷ (relOut h).obj g :=
  (Class.relabelOut_hglue η (Class.id g) h).trans
    (congrArg (Class.hglue η) (Class.relabelOut_id g h))

theorem relIn_whiskerLeft (e : Tight X' X) (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') :
    (relIn e).map (f ◁ η) = (relIn e).obj f ◁ η :=
  (Class.relabelIn_hglue (Class.id f) η e).trans
    (congrArg (fun c => Class.hglue c η) (Class.relabelIn_id f e))

theorem relIn_whiskerRight (e : Tight X' X) {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) :
    (relIn e).map (η ▷ g) = (relIn e).map η ▷ g :=
  Class.relabelIn_hglue η (Class.id g) e

theorem relOut_refl {f g : X ⟶ Y} (η : f ⟶ g) : (relOut (Tight.refl Y)).map η = η :=
  Class.relabelOut_refl η

theorem relIn_refl {f g : X ⟶ Y} (η : f ⟶ g) : (relIn (Tight.refl X)).map η = η :=
  Class.relabelIn_refl η

theorem relOut_relOut (g : Tight Y Y') (h : Tight Y' Y'') {f f' : X ⟶ Y} (η : f ⟶ f') :
    (relOut h).map ((relOut g).map η) = (relOut (g.trans h)).map η :=
  Class.relabelOut_relabelOut η g h

theorem relIn_relIn (e : Tight X' X) (d : Tight X'' X') {f f' : X ⟶ Y} (η : f ⟶ f') :
    (relIn d).map ((relIn e).map η) = (relIn (d.trans e)).map η :=
  Class.relabelIn_relabelIn η e d

theorem relIn_relOut (e : Tight X' X) (g : Tight Y Y') {f f' : X ⟶ Y} (η : f ⟶ f') :
    (relIn e).map ((relOut g).map η) = (relOut g).map ((relIn e).map η) :=
  Class.relabelIn_relabelOut η g e

/-- The squeeze which defines the left unitor commutes with relabelling the outgoing end. -/
theorem relOut_leftUnitor (g : Tight Y Y') (f : X ⟶ Y) :
    (relOut g).map (λ_ f).hom = (λ_ ((relOut g).obj f)).hom := by
  change (Class.ofDiffeo (squeezeIn f)).relabelOut g = Class.ofDiffeo (squeezeIn _)
  rw [ofDiffeo_squeezeIn f one_pos, Class.relabelOut_ofDiffeo]
  refine (congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)).trans
    (ofDiffeo_squeezeIn _ one_pos).symm
  rcases glue_cases (BordismB.cylinder X) (BordismB.relabelOut f g) x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (leftUnitDiffeo_glueL f one_pos w).trans
      (leftUnitDiffeo_glueL (BordismB.relabelOut f g) one_pos w).symm
  · exact (leftUnitDiffeo_glueR f one_pos w).trans
      (leftUnitDiffeo_glueR (BordismB.relabelOut f g) one_pos w).symm

/-- The squeeze which defines the right unitor commutes with relabelling the incoming end. -/
theorem relIn_rightUnitor (e : Tight X' X) (f : X ⟶ Y) :
    (relIn e).map (ρ_ f).hom = (ρ_ ((relIn e).obj f)).hom := by
  change (Class.ofDiffeo (squeezeOut f)).relabelIn e = Class.ofDiffeo (squeezeOut _)
  rw [ofDiffeo_squeezeOut f one_pos, Class.relabelIn_ofDiffeo]
  refine (congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)).trans
    (ofDiffeo_squeezeOut _ one_pos).symm
  rcases glue_cases (BordismB.relabelIn f e) (BordismB.cylinder Y) x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (rightUnitDiffeo_glueL f one_pos w).trans
      (rightUnitDiffeo_glueL (BordismB.relabelIn f e) one_pos w).symm
  · exact (rightUnitDiffeo_glueR f one_pos w).trans
      (rightUnitDiffeo_glueR (BordismB.relabelIn f e) one_pos w).symm

theorem outUnit_natural (g : Tight Y Y') {f f' : X ⟶ Y} (η : f ⟶ f') :
    η ▷ companion g ≫ (outUnit g f').hom = (outUnit g f).hom ≫ (relOut g).map η := by
  have e := congrArg (relOut g).map (rightUnitor_naturality η)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact (congrArg (· ≫ _) (relOut_whiskerRight g η (𝟙 Y)).symm).trans e

theorem outUnit_comp (h : Tight Z Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    (outUnit h (f ≫ g)).hom =
      (α_ f g (companion h)).hom ≫ f ◁ (outUnit h g).hom := by
  have e : (relOut h).map (ρ_ (f ≫ g)).hom =
      (relOut h).map (α_ f g (𝟙 Z)).hom ≫ (relOut h).map (f ◁ (ρ_ g).hom) := by
    rw [← Functor.map_comp, rightUnitor_comp]
  refine e.trans ?_
  refine congrArg₂ (fun a b => a ≫ b) ?_ (relOut_whiskerLeft h f (ρ_ g).hom)
  change (Class.ofDiffeo (reassociation f g (BordismB.cylinder Z))).relabelOut h =
    Class.ofDiffeo (reassociation f g (companion h))
  rw [Class.relabelOut_ofDiffeo, reassociation_eq, reassociation_eq]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  rcases glue_cases (glue f g) (BordismB.relabelOut (BordismB.cylinder Z) h) x with
    ⟨v, rfl⟩ | ⟨w, rfl⟩
  · rcases glue_cases f g v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (assocDiffeo_left f g (BordismB.cylinder Z) w).trans
        (assocDiffeo_left f g (companion h) w).symm
    · exact (assocDiffeo_middle f g (BordismB.cylinder Z) w).trans
        (assocDiffeo_middle f g (companion h) w).symm
  · exact (assocDiffeo_right f g (BordismB.cylinder Z) w).trans
      (assocDiffeo_right f g (companion h) w).symm

/-- The comparison with a composite is composing with a companion on the right. -/
theorem companionComp_eq_outUnit (φ : Tight X Y) (ψ : Tight Y Z) :
    companionComp φ ψ = outUnit ψ (companion φ) :=
  (companionComp_eq_squeeze φ ψ).trans
    (Iso.ext (Class.relabelOut_ofDiffeo (squeezeOut (companion φ)) ψ).symm)

theorem companionComp_refl_right (φ : Tight X Y) :
    (companionComp φ (Tight.refl Y)).hom = (ρ_ (companion φ)).hom := by
  rw [companionComp_eq_outUnit]
  exact relOut_refl (ρ_ (companion φ)).hom

theorem companionComp_refl_left (φ : Tight X Y) :
    (companionComp (Tight.refl X) φ).hom = (λ_ (companion φ)).hom := by
  rw [companionComp_eq_outUnit]
  exact (congrArg (relOut φ).map (unitors_equal (a := X)).symm).trans
    (relOut_leftUnitor φ (𝟙 X))

theorem companionComp_assoc (φ : Tight X Y) (ψ : Tight Y Z) (χ : Tight Z Z') :
    (companionComp φ ψ).hom ▷ companion χ ≫ (companionComp (φ.trans ψ) χ).hom =
      (α_ _ _ _).hom ≫ companion φ ◁ (companionComp ψ χ).hom ≫
        (companionComp φ (ψ.trans χ)).hom := by
  simp only [companionComp_eq_outUnit]
  have h1 := outUnit_natural χ (outUnit ψ (companion φ)).hom
  have h2 := outUnit_comp χ (companion φ) (companion ψ)
  exact h1.trans ((congrArg (· ≫ _) h2).trans ((Category.assoc _ _ _).trans
    (congrArg (fun t => _ ≫ _ ≫ t) (relOut_relOut ψ χ (ρ_ (companion φ)).hom))))

theorem inUnit_natural (φ : Tight X' X) {g g' : X ⟶ Y} (η : g ⟶ g') :
    companion φ ◁ η ≫ (inUnit φ g').hom = (inUnit φ g).hom ≫ (relIn φ).map η := by
  have e := congrArg (relIn φ).map (leftUnitor_naturality η)
  rw [Functor.map_comp, Functor.map_comp] at e
  have e' : (relIn φ).obj (𝟙 X) ◁ η ≫ (relIn φ).map (λ_ g').hom =
      (relIn φ).map (λ_ g).hom ≫ (relIn φ).map η :=
    (congrArg (· ≫ _) (relIn_whiskerLeft φ (𝟙 X) η).symm).trans e
  change _ ≫ (companionCylinder φ).hom ▷ g' ≫ (relIn φ).map (λ_ g').hom =
    ((companionCylinder φ).hom ▷ g ≫ (relIn φ).map (λ_ g).hom) ≫ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (relIn φ).map (λ_ g').hom)
    (whisker_exchange (companionCylinder φ).hom η)).trans ((Category.assoc _ _ _).trans
      ((congrArg (fun t => _ ≫ t) e').trans (Category.assoc _ _ _).symm)))

theorem inUnit_comp (φ : Tight X' X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (inUnit φ (g ≫ h)).hom = (α_ (companion φ) g h).inv ≫ (inUnit φ g).hom ▷ h := by
  have e : (relIn φ).map (λ_ (g ≫ h)).hom =
      (α_ ((relIn φ).obj (𝟙 X)) g h).inv ≫ (relIn φ).map (λ_ g).hom ▷ h := by
    rw [leftUnitor_comp, Functor.map_comp]
    refine congrArg₂ (fun a b => a ≫ b) ?_ (relIn_whiskerRight φ (λ_ g).hom h)
    change (Class.ofDiffeo (reassociation (BordismB.cylinder X) g h).symm).relabelIn φ =
      Class.ofDiffeo (reassociation ((relIn φ).obj (𝟙 X)) g h).symm
    rw [Class.relabelIn_ofDiffeo, reassociation_eq, reassociation_eq]
    refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : ∃ y, assocDiffeo ((relIn φ).obj (𝟙 X)) g h y = x :=
      (assocDiffeo ((relIn φ).obj (𝟙 X)) g h).toDiffeomorph.surjective x
    refine Eq.trans ?_ (CollarDiffeo.symm_apply_apply _ y).symm
    refine ((assocDiffeo (BordismB.cylinder X) g h).toDiffeomorph.symm_apply_eq).2 ?_
    rcases glue_cases (glue ((relIn φ).obj (𝟙 X)) g) h y with ⟨v, rfl⟩ | ⟨w, rfl⟩
    · rcases glue_cases ((relIn φ).obj (𝟙 X)) g v with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact (assocDiffeo_left ((relIn φ).obj (𝟙 X)) g h w).trans
          (assocDiffeo_left (BordismB.cylinder X) g h w).symm
      · exact (assocDiffeo_middle ((relIn φ).obj (𝟙 X)) g h w).trans
          (assocDiffeo_middle (BordismB.cylinder X) g h w).symm
    · exact (assocDiffeo_right ((relIn φ).obj (𝟙 X)) g h w).trans
        (assocDiffeo_right (BordismB.cylinder X) g h w).symm
  change (companionCylinder φ).hom ▷ (g ≫ h) ≫ (relIn φ).map (λ_ (g ≫ h)).hom =
    _ ≫ ((companionCylinder φ).hom ▷ g ≫ (relIn φ).map (λ_ g).hom) ▷ h
  exact (congrArg (fun t => _ ≫ t) e).trans (whiskerRight_assocInv _ _ h)

theorem companionCylinder_trans (φ : Tight X Y) (ψ : Tight Y Z) :
    (companionCylinder (φ.trans ψ)).hom =
      (relOut ψ).map (companionCylinder φ).hom ≫ (relIn φ).map (companionCylinder ψ).hom := by
  have e1 := congrArg₂ (fun a b => a ≫ b) (relOut_mapCyl ψ (companionDiffeo φ))
    (relIn_mapCyl φ (companionDiffeo ψ))
  exact (congrArg Iso.hom (mapCyl_congr fun _ => rfl)).trans
    (e1.trans (mapCyl_trans_hom _ _)).symm

theorem inUnit_companion (φ : Tight X Y) (ψ : Tight Y Z) :
    (inUnit φ (companion ψ)).hom =
      (companionComp φ ψ).hom ≫ (relOut ψ).map (companionCylinder φ).hom := by
  rw [companionComp_eq_outUnit]
  change (companionCylinder φ).hom ▷ companion ψ ≫ (relIn φ).map (λ_ (companion ψ)).hom = _
  refine Eq.trans ?_ (outUnit_natural ψ (companionCylinder φ).hom)
  refine congrArg (fun t => _ ≫ t) ?_
  have h1 : (λ_ (companion ψ)).hom = (relOut ψ).map (ρ_ (𝟙 Y)).hom :=
    ((congrArg Iso.hom (companionComp_eq_outUnit (Tight.refl Y) ψ).symm).trans
      (companionComp_refl_left ψ)).symm
  rw [h1]
  exact (relIn_relOut φ ψ (ρ_ (𝟙 Y)).hom).trans
    (congrArg (relOut ψ).map (relIn_rightUnitor φ (𝟙 Y)))

theorem companionComp_inUnit (φ : Tight X' X) (ψ : Tight X Y) (g : Y ⟶ Z) :
    (companionComp φ ψ).hom ▷ g ≫ (inUnit (φ.trans ψ) g).hom =
      (α_ _ _ _).hom ≫ companion φ ◁ (inUnit ψ g).hom ≫ (inUnit φ ((relIn ψ).obj g)).hom := by
  have h1 : companion φ ◁ (inUnit ψ g).hom ≫ (inUnit φ ((relIn ψ).obj g)).hom =
      (inUnit φ (companion ψ ≫ g)).hom ≫ (relIn φ).map (inUnit ψ g).hom :=
    inUnit_natural φ (inUnit ψ g).hom
  refine Eq.trans ?_ (((congrArg (fun t => (α_ _ _ _).hom ≫ t) (h1.trans
    (congrArg (· ≫ _) (inUnit_comp φ (companion ψ) g)))).trans (hom_inv_comp_cancel _ _ _))).symm
  have h2 : (relIn φ).map (inUnit ψ g).hom =
      (relIn φ).map (companionCylinder ψ).hom ▷ g ≫ (relIn (φ.trans ψ)).map (λ_ g).hom := by
    refine ((relIn φ).map_comp _ _).trans ?_
    exact congrArg₂ (fun a b => a ≫ b) (relIn_whiskerRight φ (companionCylinder ψ).hom g)
      (relIn_relIn ψ φ (λ_ g).hom)
  refine Eq.trans ?_ (congrArg₂ (fun a b => a ▷ g ≫ b) (inUnit_companion φ ψ) h2).symm
  exact (congrArg (fun t => (companionComp φ ψ).hom ▷ g ≫ t ▷ g ≫ _)
    (companionCylinder_trans φ ψ)).trans (whiskerRight_comp_comp _ _ _ _)

theorem outUnit_companionComp (ψ : Tight Y Y') (χ : Tight Y' Y'') (f : X ⟶ Y) :
    f ◁ (companionComp ψ χ).hom ≫ (outUnit (ψ.trans χ) f).hom =
      (α_ f (companion ψ) (companion χ)).inv ≫ (outUnit ψ f).hom ▷ companion χ ≫
        (outUnit χ ((relOut ψ).obj f)).hom := by
  rw [companionComp_eq_outUnit]
  refine Eq.trans ?_ ((congrArg (fun t => (α_ _ _ _).inv ≫ t)
      ((outUnit_natural χ (outUnit ψ f).hom).trans
    (congrArg (· ≫ _) (outUnit_comp χ f (companion ψ))))).trans
      (inv_hom_comp_cancel _ _ _)).symm
  exact congrArg (fun t => _ ≫ t) (relOut_relOut ψ χ (ρ_ f).hom).symm

theorem exists_slideDiffeo (ψ : Tight Y Y') (f : X ⟶ Y) (g : Y' ⟶ Z) :
    ∃ s : CollarDiffeo (glue (BordismB.relabelOut f ψ) g) (glue f (BordismB.relabelIn g ψ)),
      (∀ w, s (glueL (BordismB.relabelOut f ψ) g w) = glueL f (BordismB.relabelIn g ψ) w) ∧
        ∀ w, s (glueR (BordismB.relabelOut f ψ) g w) = glueR f (BordismB.relabelIn g ψ) w := by
  obtain ⟨s, h₁, h₂⟩ := ((IsGluing.relabelOut_left_iff ψ).1
    (isGluing_glueL_glueR (BordismB.relabelOut f ψ) g)).exists_collarDiffeo
      (isGluing_glueL_glueR f (BordismB.relabelIn g ψ)) (CollarDiffeo.refl f)
      (CollarDiffeo.refl (BordismB.relabelIn g ψ))
  exact ⟨s, h₁, h₂⟩

/-- A diffeomorphism of the middle end slides from one bordism of a gluing to the other. -/
def slideDiffeo (ψ : Tight Y Y') (f : X ⟶ Y) (g : Y' ⟶ Z) :
    CollarDiffeo (glue (BordismB.relabelOut f ψ) g) (glue f (BordismB.relabelIn g ψ)) :=
  Classical.choose (exists_slideDiffeo ψ f g)

theorem slideDiffeo_glueL (ψ : Tight Y Y') (f : X ⟶ Y) (g : Y' ⟶ Z) (w) :
    slideDiffeo ψ f g (glueL (BordismB.relabelOut f ψ) g w) =
      glueL f (BordismB.relabelIn g ψ) w :=
  (Classical.choose_spec (exists_slideDiffeo ψ f g)).1 w

theorem slideDiffeo_glueR (ψ : Tight Y Y') (f : X ⟶ Y) (g : Y' ⟶ Z) (w) :
    slideDiffeo ψ f g (glueR (BordismB.relabelOut f ψ) g w) =
      glueR f (BordismB.relabelIn g ψ) w :=
  (Classical.choose_spec (exists_slideDiffeo ψ f g)).2 w

/-- The slide, as a 2-isomorphism. -/
def slide (ψ : Tight Y Y') (f : X ⟶ Y) (g : Y' ⟶ Z) :
    (relOut ψ).obj f ≫ g ≅ f ≫ (relIn ψ).obj g :=
  mapCyl (X := X) (Y := Z) (slideDiffeo ψ f g)

theorem slide_natural (ψ : Tight Y Y') {f f' : X ⟶ Y} (p : CollarDiffeo f f') (g : Y' ⟶ Z) :
    (relOut ψ).map (mapCyl p).hom ▷ g ≫ (slide ψ f' g).hom =
      (slide ψ f g).hom ≫ (mapCyl p).hom ▷ (relIn ψ).obj g := by
  refine (congrArg₂ (fun a b => a ≫ b) ((congrArg (fun t => t ▷ g) (relOut_mapCyl ψ p)).trans
    (mapCyl_whiskerRight (p.relabelOut ψ) g)) rfl).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (slide ψ f g).hom ≫ t)
    (mapCyl_whiskerRight p ((relIn ψ).obj g))).symm
  refine (mapCyl_trans_hom _ _).trans (Eq.trans (congrArg Iso.hom (mapCyl_congr fun x => ?_))
    (mapCyl_trans_hom _ _).symm)
  rcases glue_cases (BordismB.relabelOut f ψ) g x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (congrArg _ (glueDiffeo_glueL _ _ w)).trans ((slideDiffeo_glueL ψ f' g _).trans
      ((congrArg _ (slideDiffeo_glueL ψ f g w)).trans
        (glueDiffeo_glueL p (CollarDiffeo.refl ((relIn ψ).obj g)) w)).symm)
  · exact (congrArg _ (glueDiffeo_glueR _ _ w)).trans ((slideDiffeo_glueR ψ f' g _).trans
      ((congrArg _ (slideDiffeo_glueR ψ f g w)).trans
        (glueDiffeo_glueR p (CollarDiffeo.refl ((relIn ψ).obj g)) w)).symm)

theorem slide_associator (ψ : Tight Z Z') (f : X ⟶ Y) (g : Y ⟶ Z) {W : CobBicat m}
    (h : Z' ⟶ W) :
    (α_ f ((relOut ψ).obj g) h).hom ≫ f ◁ (slide ψ g h).hom =
      (slide ψ (f ≫ g) h).hom ≫ (α_ f g ((relIn ψ).obj h)).hom := by
  change (mapCyl (reassociation f ((relOut ψ).obj g) h)).hom ≫ f ◁ (slide ψ g h).hom =
    _ ≫ (mapCyl (reassociation f g ((relIn ψ).obj h))).hom
  refine (congrArg (fun t => _ ≫ t) (mapCyl_whiskerLeft f (slideDiffeo ψ g h))).trans ?_
  refine (mapCyl_trans_hom _ _).trans (Eq.trans (congrArg Iso.hom (mapCyl_congr fun x => ?_))
    (mapCyl_trans_hom _ _).symm)
  rw [reassociation_eq, reassociation_eq]
  rcases glue_cases (glue f (BordismB.relabelOut g ψ)) h x with ⟨v, rfl⟩ | ⟨w, rfl⟩
  · rcases glue_cases f (BordismB.relabelOut g ψ) v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine (congrArg _ (assocDiffeo_left f ((relOut ψ).obj g) h w)).trans ?_
      refine (glueDiffeo_glueL _ _ w).trans ?_
      exact ((congrArg _ (slideDiffeo_glueL ψ (f ≫ g) h _)).trans
        (assocDiffeo_left f g ((relIn ψ).obj h) w)).symm
    · refine (congrArg _ (assocDiffeo_middle f ((relOut ψ).obj g) h w)).trans ?_
      refine (glueDiffeo_glueR _ _ _).trans ?_
      refine (congrArg _ (slideDiffeo_glueL ψ g h w)).trans ?_
      exact ((congrArg _ (slideDiffeo_glueL ψ (f ≫ g) h _)).trans
        (assocDiffeo_middle f g ((relIn ψ).obj h) w)).symm
  · refine (congrArg _ (assocDiffeo_right f ((relOut ψ).obj g) h w)).trans ?_
    refine (glueDiffeo_glueR _ _ _).trans ?_
    refine (congrArg _ (slideDiffeo_glueR ψ g h w)).trans ?_
    exact ((congrArg _ (slideDiffeo_glueR ψ (f ≫ g) h w)).trans
      (assocDiffeo_right f g ((relIn ψ).obj h) w)).symm

theorem inUnit_eq_slide (φ : Tight X' X) (g : X ⟶ Y) :
    (inUnit φ g).hom = (slide φ (𝟙 X') g).hom ≫ (λ_ ((relIn φ).obj g)).hom := by
  change (mapCyl (companionDiffeo φ)).hom ▷ g ≫ (relIn φ).map (mapCyl (squeezeIn g)).hom =
    (slide φ (𝟙 X') g).hom ≫ Class.ofDiffeo (squeezeIn _)
  rw [mapCyl_whiskerRight]
  change Class.vcomp (Class.ofDiffeo _) ((Class.ofDiffeo (squeezeIn g)).relabelIn φ) =
    Class.vcomp (Class.ofDiffeo _) (Class.ofDiffeo (squeezeIn _))
  rw [ofDiffeo_squeezeIn g one_pos, ofDiffeo_squeezeIn _ one_pos, Class.relabelIn_ofDiffeo]
  refine (Class.vcomp_ofDiffeo _ _).trans (Eq.trans ?_ (Class.vcomp_ofDiffeo _ _).symm)
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  rcases glue_cases (BordismB.relabelOut (BordismB.cylinder X') φ) g x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · refine (congrArg _ (glueDiffeo_glueL _ _ w)).trans ?_
    refine (leftUnitDiffeo_glueL g one_pos _).trans ?_
    exact ((congrArg _ (slideDiffeo_glueL φ (𝟙 X') g w)).trans
      (leftUnitDiffeo_glueL ((relIn φ).obj g) one_pos w)).symm
  · refine (congrArg _ (glueDiffeo_glueR _ _ w)).trans ?_
    refine (leftUnitDiffeo_glueR g one_pos _).trans ?_
    refine Eq.trans ?_ ((congrArg _ (slideDiffeo_glueR φ (𝟙 X') g w)).trans
      (leftUnitDiffeo_glueR ((relIn φ).obj g) one_pos w)).symm
    exact (collarTwist_comp_equiv (injective_shrunkCollar g.injective_inCollar one_pos)
      φ.toEquiv stdShift w).symm

theorem whiskerLeft_inUnit (ψ : Tight Y Y') (f : X ⟶ Y) (g : Y' ⟶ Z) :
    f ◁ (inUnit ψ g).hom =
      (α_ f (companion ψ) g).inv ≫ (outUnit ψ f).hom ▷ g ≫ (slide ψ f g).hom := by
  refine (congrArg (fun t => f ◁ t) (inUnit_eq_slide ψ g)).trans
    ((whiskerLeft_comp f _ _).trans ?_)
  have t : f ◁ (λ_ ((relIn ψ).obj g)).hom =
      (α_ _ _ _).inv ≫ (ρ_ f).hom ▷ (relIn ψ).obj g := by
    rw [← triangle, Iso.inv_hom_id_assoc]
  have n : (outUnit ψ f).hom ▷ g ≫ (slide ψ f g).hom =
      (slide ψ (f ≫ 𝟙 Y) g).hom ≫ (ρ_ f).hom ▷ (relIn ψ).obj g :=
    slide_natural ψ (squeezeOut f) g
  have a := slide_associator ψ f (𝟙 Y) g
  have a' : f ◁ (slide ψ (𝟙 Y) g).hom =
      (α_ f ((relOut ψ).obj (𝟙 Y)) g).inv ≫ (slide ψ (f ≫ 𝟙 Y) g).hom ≫
        (α_ f (𝟙 Y) ((relIn ψ).obj g)).hom := by
    exact (Iso.eq_inv_comp _).2 a
  exact ((congrArg₂ (fun u v => u ≫ v) a' t).trans (inv_comp_hom_inv_comp _ _ _ _)).trans
    (congrArg (fun u => (α_ f (companion ψ) g).inv ≫ u) n.symm)

theorem cell_hom (φ : Tight X X') (ψ : Tight Y Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (p : CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ)) :
    (cell φ ψ p).hom = (outUnit ψ f).hom ≫ (mapCyl (X := X) (Y := Y') p).hom ≫
      (inUnit φ g).inv :=
  rfl

/-- The square of the identity is the composite of the two unitors. -/
theorem cell_refl (f : X ⟶ Y) :
    cell (Tight.refl X) (Tight.refl Y) (f := f) (g := f) (CollarDiffeo.refl f) =
      ρ_ f ≪≫ (λ_ f).symm := by
  have h1 : outUnit (Tight.refl Y) f = ρ_ f := Iso.ext (relOut_refl (ρ_ f).hom)
  have h2 : inUnit (Tight.refl X) f = λ_ f := by
    refine Iso.ext ?_
    have hJ : companionCylinder (Tight.refl X) = Iso.refl (𝟙 X) :=
      (mapCyl_congr fun _ => rfl).trans (mapCyl_refl _)
    change (companionCylinder (Tight.refl X)).hom ▷ f ≫ (relIn (Tight.refl X)).map (λ_ f).hom = _
    rw [hJ, relIn_refl]
    exact (congrArg (· ≫ (λ_ f).hom) (id_whiskerRight _ _)).trans (Category.id_comp _)
  refine Iso.ext ?_
  refine (congrArg₂ (fun a b => a ≫ b) (congrArg Iso.hom h1)
    (congrArg₂ (fun a b => a ≫ b) (congrArg Iso.hom (mapCyl_refl f))
      (congrArg Iso.inv h2))).trans ?_
  exact congrArg (fun t => _ ≫ t) (Category.id_comp _)

open scoped Manifold in
/-- The classes of two related bordisms between bordisms commute with the isomorphisms which
relate their ends. -/
theorem mk_vcomp_ofDiffeo {M N : ClosedManifold m} {S T S' T' : BordismB M N}
    (p : CollarDiffeo S S') (q : CollarDiffeo T T') (W : TwoBordism S T) (W' : TwoBordism S' T')
    (Φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ x : EuclideanHalfSpace 1 × S.carrier, x.1.1 0 < ε →
      Φ (W.sourceCollar x) = W'.sourceCollar (x.1, p x.2))
    (ht : ∀ x : EuclideanHalfSpace 1 × T.carrier, x.1.1 0 < ε →
      Φ (W.targetCollar x) = W'.targetCollar (x.1, q x.2))
    (hi : ∀ x, x.1.1 0 < ε → Φ (W.inCollar x) = W'.inCollar x)
    (ho : ∀ x, x.1.1 0 < ε → Φ (W.outCollar x) = W'.outCollar x) :
    Class.vcomp (Class.mk W) (Class.ofDiffeo q) = Class.vcomp (Class.ofDiffeo p) (Class.mk W') := by
  have e₁ := Class.IsVComp.eq_vcomp (Class.isVComp_relabelTarget (isGluing_cylinderMap_std M)
    (isGluing_cylinderMap_std N) W q.toDiffeomorph q.inCollar q.outCollar)
  have e₂ := Class.IsVComp.eq_vcomp (Class.isVComp_relabelSource (isGluing_cylinderMap_std M)
    (isGluing_cylinderMap_std N) W' p.symm.toDiffeomorph p.symm.inCollar p.symm.outCollar
    p.symm.symm.inCollar p.symm.symm.outCollar)
  refine e₁.symm.trans (Eq.trans ?_ e₂)
  refine Class.mk_eq_mk_iff.2 ⟨Φ, ε, hε, ?_, ?_, hi, ho⟩
  · exact fun x hx => hs x hx
  · intro x hx
    refine (ht (x.1, q.symm x.2) hx).trans ?_
    exact congrArg (fun y => W'.targetCollar (x.1, y)) (q.apply_symm_apply x.2)

/-- Squares are natural in classes: if two classes correspond under the isomorphisms, then they
commute with the cells. -/
theorem cell_natural (φ : Tight X X') (ψ : Tight Y Y') {f f₂ : X ⟶ Y} {g g₂ : X' ⟶ Y'}
    (p : CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ))
    (p₂ : CollarDiffeo (BordismB.relabelOut f₂ ψ) (BordismB.relabelIn g₂ φ))
    (η : f ⟶ f₂) (θ : g ⟶ g₂)
    (h : (relOut ψ).map η ≫ (mapCyl (X := X) (Y := Y') p₂).hom =
      (mapCyl (X := X) (Y := Y') p).hom ≫ (relIn φ).map θ) :
    η ▷ companion ψ ≫ (cell φ ψ p₂).hom = (cell φ ψ p).hom ≫ companion φ ◁ θ := by
  exact conjugate_natural (outUnit ψ f) (outUnit ψ f₂) (mapCyl (X := X) (Y := Y') p)
    (mapCyl (X := X) (Y := Y') p₂) (inUnit φ g) (inUnit φ g₂) (outUnit_natural ψ η)
    (inUnit_natural φ θ) h

/-- The isomorphism of two gluings glued from two squares with a common side. -/
def glueSquare {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (p : CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn f' φ))
    (q : CollarDiffeo (BordismB.relabelOut g χ) (BordismB.relabelIn g' ψ)) :
    CollarDiffeo (BordismB.relabelOut (glue f g) χ) (BordismB.relabelIn (glue f' g') φ) :=
  ((glueDiffeo (CollarDiffeo.refl f) q).trans (slideDiffeo ψ f g').symm).trans
    (glueDiffeo p (CollarDiffeo.refl g'))

/-- Squares glued along a common side give the composite of the cells. -/
theorem cell_glue {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (p : CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn f' φ))
    (q : CollarDiffeo (BordismB.relabelOut g χ) (BordismB.relabelIn g' ψ)) :
    (cell φ χ (f := f ≫ g) (g := f' ≫ g') (glueSquare p q)).hom =
      (α_ _ _ _).hom ≫ f ◁ (cell ψ χ q).hom ≫ (α_ _ _ _).inv ≫ (cell φ ψ p).hom ▷ g' ≫
        (α_ _ _ _).hom := by
  have e : (mapCyl (X := X) (Y := Z') (glueSquare p q)).hom =
      f ◁ (mapCyl (X := Y) (Y := Z') q).hom ≫ (slide ψ f g').inv ≫
        (mapCyl (X := X) (Y := Y') p).hom ▷ g' := by
    refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ b) (mapCyl_whiskerLeft f q)
      (congrArg (fun t => (slide ψ f g').inv ≫ t) (mapCyl_whiskerRight p g'))).symm
    exact ((congrArg (fun t => _ ≫ t) (mapCyl_trans_hom (slideDiffeo ψ f g').symm _)).trans
      (mapCyl_trans_hom _ _)).trans (congrArg Iso.hom (mapCyl_congr fun _ => rfl)) |>.symm
  refine (congrArg₂ (fun a b => a ≫ b) (outUnit_comp χ f g) (congrArg₂ (fun a b => a ≫ b) e
    (inv_eq_of_hom_eq g' (inUnit φ (f' ≫ g')) (inUnit φ f') (inUnit_comp φ f' g')))).trans ?_
  exact paste_glue (outUnit χ g) (mapCyl (X := Y) (Y := Z') q) (inUnit ψ g') (outUnit ψ f)
    (mapCyl (X := X) (Y := Y') p) (inUnit φ f') (slide ψ f g') (whiskerLeft_inUnit ψ f g')

theorem outUnit_relIn (φ : Tight X' X) (ψ : Tight Y Y') (g : X ⟶ Y) :
    (outUnit ψ ((relIn φ).obj g)).hom = (relIn φ).map (outUnit ψ g).hom :=
  ((relIn_relOut φ ψ (ρ_ g).hom).trans
    (congrArg (relOut ψ).map (relIn_rightUnitor φ g))).symm

/-- The relabellings of the two ends commute with the comparisons. -/
theorem inUnit_outUnit (φ : Tight X X') (ψ : Tight Y Y') (g : X' ⟶ Y) :
    (inUnit φ g).hom ▷ companion ψ ≫ (outUnit ψ ((relIn φ).obj g)).hom =
      (α_ _ _ _).hom ≫ companion φ ◁ (outUnit ψ g).hom ≫ (inUnit φ ((relOut ψ).obj g)).hom := by
  refine (congrArg (fun t => _ ≫ t) (outUnit_relIn φ ψ g)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => _ ≫ t) (inUnit_natural φ (outUnit ψ g).hom)).symm
  exact (Iso.hom_inv_id_assoc _ _).symm.trans (congrArg (fun t => (α_ _ _ _).hom ≫ t)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (inUnit_comp φ g _).symm)))

/-- Squares pasted along a common bordism give the pasted cells. -/
theorem cell_trans {φ₁ : Tight X X'} {φ₂ : Tight X' X''} {ψ₁ : Tight Y Y'} {ψ₂ : Tight Y' Y''}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''}
    (p : CollarDiffeo (BordismB.relabelOut f ψ₁) (BordismB.relabelIn g φ₁))
    (q : CollarDiffeo (BordismB.relabelOut g ψ₂) (BordismB.relabelIn h φ₂)) :
    f ◁ (companionComp ψ₁ ψ₂).hom ≫
        (cell (φ₁.trans φ₂) (ψ₁.trans ψ₂) ((p.relabelOut ψ₂).trans (q.relabelIn φ₁))).hom =
      (α_ _ _ _).inv ≫ (cell φ₁ ψ₁ p).hom ▷ companion ψ₂ ≫ (α_ _ _ _).hom ≫
        companion φ₁ ◁ (cell φ₂ ψ₂ q).hom ≫ (α_ _ _ _).inv ≫
          (companionComp φ₁ φ₂).hom ▷ h := by
  have e : (mapCyl (X := X) (Y := Y'') ((p.relabelOut ψ₂).trans (q.relabelIn φ₁))).hom =
      (relOut ψ₂).map (mapCyl (X := X) (Y := Y') p).hom ≫
        (relIn φ₁).map (mapCyl (X := X') (Y := Y'') q).hom :=
    ((congrArg₂ (fun a b => a ≫ b) (relOut_mapCyl ψ₂ p) (relIn_mapCyl φ₁ q)).trans
      (mapCyl_trans_hom _ _)).symm
  exact paste_trans (outUnit_companionComp ψ₁ ψ₂ f) e
    (outUnit_natural ψ₂ (mapCyl (X := X) (Y := Y') p).hom) (inUnit_outUnit φ₁ ψ₂ g)
    (inUnit_natural φ₁ (mapCyl (X := X') (Y := Y'') q).hom)
    (companionComp_inUnit φ₁ φ₂ h)

/-- The isomorphism of cylinders of a commuting square of diffeomorphisms: `(u, x) ↦ (u, φ x)`. -/
def companionSquare {φ : Tight X X'} {χ' : Tight X' Y'} {ρ : Tight X Y'} (h : ρ = φ.trans χ') :
    CollarDiffeo (BordismB.ofDiffeo ρ) (BordismB.relabelIn (BordismB.ofDiffeo χ') φ) where
  toDiffeomorph := cylinderCongrDiffeomorph φ
  inCollar := ⟨1, one_pos, fun _ _ => rfl⟩
  outCollar := by
    subst h
    exact ⟨1, one_pos, fun p _ => Prod.ext rfl (φ.apply_symm_apply (χ'.symm p.2))⟩

/-- The cell of a commuting square of diffeomorphisms is the composite of the isomorphisms between
their 1-morphisms. -/
theorem cell_companion {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight X Y} {χ' : Tight X' Y'}
    (h : χ.trans ψ = φ.trans χ') :
    (cell φ ψ (f := companion χ) (g := companion χ') (companionSquare h)).hom =
      (companionComp χ ψ).hom ≫ eqToHom (congrArg companion h) ≫ (companionComp φ χ').inv := by
  have key : ∀ {ρ : Tight X Y'} (h : ρ = φ.trans χ'),
      (mapCyl (X := X) (Y := Y') (companionSquare h)).hom =
        eqToHom (congrArg companion h) ≫ (relOut χ').map (companionCylinder φ).hom := by
    intro ρ h
    subst h
    exact ((Category.id_comp _).trans ((relOut_mapCyl χ' (companionDiffeo φ)).trans
      (congrArg Iso.hom (mapCyl_congr fun _ => rfl)))).symm
  rw [companionComp_eq_outUnit χ ψ]
  exact comp_conjugate_inv (outUnit ψ (companion χ)) (inUnit φ (companion χ'))
    (companionComp φ χ') (inUnit_companion φ χ') (key h)

end CobBicat

end

end Unoriented
