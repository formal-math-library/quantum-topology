import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Extending endomorphisms along a sheafification

For a locally bijective map `θ : Q ⟶ F` from a presheaf of abelian groups to a sheaf, natural
endomorphisms of `Q` on the opens inside a fixed open extend uniquely to endomorphisms of `F`.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace ClassicalLanglands

variable {X : TopCat.{u}} {Q : TopCat.Presheaf AddCommGrpCat.{u} X}
  {F : TopCat.Sheaf AddCommGrpCat.{u} X} (θ : Q ⟶ F.obj)

/-- Restriction of sections of a presheaf of abelian groups. -/
abbrev resAb (Q : TopCat.Presheaf AddCommGrpCat.{u} X) {V W : Opens X} (h : W ≤ V) :
    Q.obj (op V) →+ Q.obj (op W) :=
  (Q.map (homOfLE h).op).hom

omit θ in
lemma resAb_resAb (Q : TopCat.Presheaf AddCommGrpCat.{u} X) {V W W' : Opens X} (h : W ≤ V)
    (h' : W' ≤ W) (a : Q.obj (op V)) : resAb Q h' (resAb Q h a) = resAb Q (h'.trans h) a :=
  (ConcreteCategory.congr_hom (Q.map_comp (homOfLE h).op (homOfLE h').op) a).symm

lemma app_resAb {V W : Opens X} (h : W ≤ V) (a : Q.obj (op V)) :
    θ.app (op W) (resAb Q h a) = resAb F.obj h (θ.app (op V) a) :=
  ConcreteCategory.congr_hom (θ.naturality (homOfLE h).op) a

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) θ]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) θ]

omit [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) θ] in
lemma exists_eq_nhd {V : Opens X} {a b : Q.obj (op V)}
    (h : θ.app (op V) a = θ.app (op V) b) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hW : W ≤ V), x ∈ W ∧ resAb Q hW a = resAb Q hW b := by
  obtain ⟨W, i, hi, hxW⟩ :=
    (Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X) θ a b h) x hx
  exact ⟨W, i.le, hxW, hi⟩

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) θ] in
lemma exists_preimage_nhd {V : Opens X} (s : F.obj.obj (op V)) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hW : W ≤ V) (a : Q.obj (op W)), x ∈ W ∧
      θ.app (op W) a = resAb F.obj hW s := by
  obtain ⟨W, i, ⟨a, ha⟩, hxW⟩ :=
    (Presheaf.imageSieve_mem (Opens.grothendieckTopology X) θ s) x hx
  exact ⟨W, i.le, a, hxW, ha⟩

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) θ] in
/-- Two natural additive maps out of the sheaf into a sheaf agree if they agree on the image
of `θ`. -/
lemma eq_of_eq_on_image {G : TopCat.Sheaf AddCommGrpCat.{u} X} {V : Opens X}
    {a b : ∀ W : Opens X, W ≤ V → F.obj.obj (op W) → G.obj.obj (op W)}
    (ha : ∀ (W W' : Opens X) (h : W ≤ V) (h' : W' ≤ W) (s : F.obj.obj (op W)),
      resAb G.obj h' (a W h s) = a W' (h'.trans h) (resAb F.obj h' s))
    (hb : ∀ (W W' : Opens X) (h : W ≤ V) (h' : W' ≤ W) (s : F.obj.obj (op W)),
      resAb G.obj h' (b W h s) = b W' (h'.trans h) (resAb F.obj h' s))
    (hab : ∀ (W : Opens X) (h : W ≤ V) (q : Q.obj (op W)),
      a W h (θ.app (op W) q) = b W h (θ.app (op W) q))
    {W : Opens X} (h : W ≤ V) (s : F.obj.obj (op W)) : a W h s = b W h s := by
  choose W' hW' q hx hq using fun x : W => exists_preimage_nhd θ s x.2
  refine G.eq_of_locally_eq' W' W (fun x => homOfLE (hW' x))
    (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx _⟩) _ _ fun x => ?_
  change resAb G.obj (hW' x) (a W h s) = resAb G.obj (hW' x) (b W h s)
  rw [ha W (W' x) h (hW' x), hb W (W' x) h (hW' x), ← hq x, hab (W' x) _ (q x)]

variable (Q) in
/-- The endomorphisms of a presheaf restricted to the opens inside `V₀`, that is, natural
additive endomorphisms of its sections on these opens. -/
def LocalEnd (V₀ : Opens X) : Type u :=
  (Over.forget V₀).op ⋙ Q ⟶ (Over.forget V₀).op ⋙ Q

variable {V₀ : Opens X}

/-- The endomorphism of the sections on an open inside `V₀`. -/
def LocalEnd.app (e : LocalEnd Q V₀) {V : Opens X} (h : V ≤ V₀) : Q.obj (op V) →+ Q.obj (op V) :=
  (NatTrans.app e (op (Over.mk (homOfLE h)))).hom

omit θ in
/-- The endomorphisms commute with restriction. -/
lemma LocalEnd.map (e : LocalEnd Q V₀) {V W : Opens X} (h : V ≤ V₀) (i : W ≤ V)
    (a : Q.obj (op V)) : resAb Q i (e.app h a) = e.app (i.trans h) (resAb Q i a) :=
  (ConcreteCategory.congr_hom (NatTrans.naturality e
    (Over.homMk (homOfLE i) : Over.mk (homOfLE (i.trans h)) ⟶ Over.mk (homOfLE h)).op) a).symm

omit θ in
/-- A family of additive endomorphisms commuting with restriction gives a local endomorphism. -/
def LocalEnd.ofFamily (app : ∀ {V : Opens X}, V ≤ V₀ → (Q.obj (op V) →+ Q.obj (op V)))
    (map : ∀ {V W : Opens X} (h : V ≤ V₀) (i : W ≤ V) (a : Q.obj (op V)),
      resAb Q i (app h a) = app (i.trans h) (resAb Q i a)) : LocalEnd Q V₀ where
  app U := AddCommGrpCat.ofHom (app U.unop.hom.le)
  naturality U _ f := AddCommGrpCat.ext fun a => (map U.unop.hom.le f.unop.left.le a).symm

variable {θ}
variable (e : LocalEnd Q V₀)

omit [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) θ] in
lemma LocalEnd.app_congr {V : Opens X} (h : V ≤ V₀) {a b : Q.obj (op V)}
    (hab : θ.app (op V) a = θ.app (op V) b) :
    θ.app (op V) (e.app h a) = θ.app (op V) (e.app h b) := by
  choose W hW hx heq using fun x : V => exists_eq_nhd θ hab x.2
  refine F.eq_of_locally_eq' W V (fun x => homOfLE (hW x))
    (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx _⟩) _ _ fun x => ?_
  change resAb F.obj (hW x) _ = resAb F.obj (hW x) _
  rw [← app_resAb, ← app_resAb, e.map h (hW x), e.map h (hW x), heq x]

lemma LocalEnd.existsUnique_extension {V : Opens X} (h : V ≤ V₀) (s : F.obj.obj (op V)) :
    ∃! t : F.obj.obj (op V), ∀ (W : Opens X) (i : W ≤ V) (a : Q.obj (op W)),
      θ.app (op W) a = resAb F.obj i s → resAb F.obj i t = θ.app (op W) (e.app (i.trans h) a) := by
  let ι := {p : Σ W : {W : Opens X // W ≤ V}, Q.obj (op W.1) //
    θ.app (op p.1.1) p.2 = resAb F.obj p.1.2 s}
  have hcov : V ≤ iSup fun p : ι => p.1.1.1 := fun x hx => by
    obtain ⟨W, hW, a, hxW, ha⟩ := exists_preimage_nhd θ s hx
    exact Opens.mem_iSup.2 ⟨⟨⟨⟨W, hW⟩, a⟩, ha⟩, hxW⟩
  obtain ⟨t, ht, htu⟩ := F.existsUnique_gluing' (fun p : ι => p.1.1.1) V
    (fun p => homOfLE p.1.1.2) hcov
    (fun p => θ.app (op p.1.1.1) (e.app (p.1.1.2.trans h) p.1.2)) fun p p' => by
      change resAb F.obj inf_le_left _ = resAb F.obj inf_le_right _
      rw [← app_resAb, ← app_resAb, e.map _ inf_le_left, e.map _ inf_le_right]
      refine e.app_congr _ ?_
      rw [app_resAb, app_resAb, p.2, p'.2, resAb_resAb, resAb_resAb]
  exact ⟨t, fun W i a ha => ht ⟨⟨⟨W, i⟩, a⟩, ha⟩,
    fun t' ht' => htu t' fun p => ht' p.1.1.1 p.1.1.2 p.1.2 p.2⟩

variable (θ) in
/-- The extension to the sheaf, on one section. -/
def LocalEnd.extendFun {V : Opens X} (h : V ≤ V₀) (s : F.obj.obj (op V)) : F.obj.obj (op V) :=
  (e.existsUnique_extension (θ := θ) h s).exists.choose

lemma LocalEnd.extendFun_spec {V : Opens X} (h : V ≤ V₀) (s : F.obj.obj (op V)) {W : Opens X}
    (i : W ≤ V) (a : Q.obj (op W)) (ha : θ.app (op W) a = resAb F.obj i s) :
    resAb F.obj i (e.extendFun θ h s) = θ.app (op W) (e.app (i.trans h) a) :=
  (e.existsUnique_extension (θ := θ) h s).exists.choose_spec W i a ha

lemma LocalEnd.extendFun_res {V W : Opens X} (h : V ≤ V₀) (i : W ≤ V) (s : F.obj.obj (op V)) :
    resAb F.obj i (e.extendFun θ h s) = e.extendFun θ (i.trans h) (resAb F.obj i s) := by
  refine (e.existsUnique_extension (θ := θ) (i.trans h) (resAb F.obj i s)).unique
    (fun W' i' a ha => ?_) fun W' i' a ha => e.extendFun_spec (i.trans h) _ i' a ha
  rw [resAb_resAb] at ha ⊢
  exact e.extendFun_spec h s (i'.trans i) a ha

/-- The extension of the endomorphisms to the sheaf. -/
def LocalEnd.extend (θ : Q ⟶ F.obj) [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) θ]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) θ] {V : Opens X} (h : V ≤ V₀) :
    F.obj.obj (op V) →+ F.obj.obj (op V) :=
  AddMonoidHom.mk' (e.extendFun θ h) fun s t => by
    choose W hW a hx ha using fun x : V => exists_preimage_nhd θ s x.2
    choose W' hW' b hx' hb using fun x : V => exists_preimage_nhd θ t x.2
    refine F.eq_of_locally_eq' (fun x => W x ⊓ W' x) V
      (fun x => homOfLE (inf_le_left.trans (hW x)))
      (fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx _, hx' _⟩) _ _ fun x => ?_
    change resAb F.obj (inf_le_left.trans (hW x)) _ = resAb F.obj (inf_le_left.trans (hW x)) _
    have hs : θ.app (op (W x ⊓ W' x)) (resAb Q inf_le_left (a x)) =
        resAb F.obj (inf_le_left.trans (hW x)) s := by rw [app_resAb, ha, resAb_resAb]
    have ht : θ.app (op (W x ⊓ W' x)) (resAb Q inf_le_right (b x)) =
        resAb F.obj (inf_le_left.trans (hW x)) t := by rw [app_resAb, hb, resAb_resAb]
    rw [map_add, e.extendFun_spec h s _ _ hs, e.extendFun_spec h t _ _ ht,
      e.extendFun_spec h (s + t) _ (resAb Q inf_le_left (a x) + resAb Q inf_le_right (b x))
        (by rw [map_add, map_add, hs, ht]), map_add, map_add]

lemma LocalEnd.extend_res {V W : Opens X} (h : V ≤ V₀) (i : W ≤ V) (s : F.obj.obj (op V)) :
    resAb F.obj i (e.extend θ h s) = e.extend θ (i.trans h) (resAb F.obj i s) :=
  e.extendFun_res h i s

lemma LocalEnd.extend_app {V : Opens X} (h : V ≤ V₀) (a : Q.obj (op V)) :
    e.extend θ h (θ.app (op V) a) = θ.app (op V) (e.app h a) := by
  have := e.extendFun_spec (θ := θ) h (θ.app (op V) a) le_rfl a
    ((ConcreteCategory.congr_hom (F.obj.map_id (op V)) _).symm)
  exact ((ConcreteCategory.congr_hom (F.obj.map_id (op V)) _).symm).trans this

end ClassicalLanglands
