/-
The class of a line bundle, carried along a homomorphism from the units.
-/
import Canon.ClassicalLanglands.ChernClass
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.SectionClass
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# The class of a line bundle under a homomorphism from the units

A line bundle `L` on a scheme `X` has a class in `H¹(X, O_X^×)`, the class of its change of frames.
A homomorphism `θ : O_X^× → F` to a sheaf of modules carries it to `H¹(X, F)`: this is the image of
`1` under the connecting map of the extension of the constant sheaf by `F` whose sections over `r`
assign to each frame `e` a section `φ(e)` of `F` with `φ(g e) = φ(e) + r θ(g)`.

## Main definitions

* `ClassicalLanglands.UnitsHom`: a homomorphism from the sheaf of units to a sheaf of modules.
* `ClassicalLanglands.UnitsHom.extension`: the extension of a line bundle.
* `ClassicalLanglands.UnitsHom.lineClass`: its class.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : Type u} [CommRing R]

/-- A homomorphism from the sheaf of units `O_X^×` to a sheaf of modules. -/
structure UnitsHom (F : Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} R)) where
  /-- The homomorphism on an open. -/
  app (U : X.left.Opens) : Additive Γ(X.left, U)ˣ →+ F.obj.obj (op U)
  /-- The homomorphisms commute with restriction. -/
  map_app {U V : X.left.Opens} (h : V ≤ U) (g : Γ(X.left, U)ˣ) :
    (F.obj.map (homOfLE h).op).hom (app U (.ofMul g)) =
      app V (.ofMul (Units.map (X.left.presheaf.map (homOfLE h).op).hom.toMonoidHom g))

namespace UnitsHom

variable {F : Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} R)} (θ : UnitsHom F)
  (L : X.left.Modules)

/-- The sections of the extension over the constant `r`: a section of `F` for every frame of `L`,
which a change of frame `g` changes by `r θ(g)`. -/
def extensionSections (U : X.left.Opens) :
    Submodule R (R × ∀ c : Frame L U, F.obj.obj (op c.support.1)) where
  carrier := {p | ∀ (c d : Frame L U) (h : d.support.1 ≤ c.support.1)
    (g : Γ(X.left, d.support.1)ˣ),
      d.vec = (g : Γ(X.left, d.support.1)) • L.presheaf.map (homOfLE h).op c.vec →
        p.2 d = (F.obj.map (homOfLE h).op).hom (p.2 c) + p.1 • θ.app d.support.1 (.ofMul g)}
  zero_mem' c d h g _ := by simp
  add_mem' {p q} hp hq c d h g hg := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, hp c d h g hg, hq c d h g hg,
      add_smul]
    abel
  smul_mem' r p hp c d h g hg := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, hp c d h g hg, smul_add,
      smul_eq_mul, mul_smul]

/-- Restriction of sections of the extension. -/
def restrictExtension {U V : X.left.Opens} (h : V ≤ U) :
    θ.extensionSections L U →ₗ[R] θ.extensionSections L V where
  toFun p := ⟨(p.1.1, fun c => p.1.2 (c.widen h)),
    fun c d hcd g hg => p.2 (c.widen h) (d.widen h) hcd g hg⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The extension before it is made a sheaf. -/
def extensionPresheaf : (Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj U := ModuleCat.of R (θ.extensionSections L U.unop)
  map i := ModuleCat.ofHom (θ.restrictExtension L i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A section of `F`, restricted to the supports of all frames. -/
def constantsToExtension : F.obj ⟶ θ.extensionPresheaf L where
  app U := ModuleCat.ofHom
    { toFun := fun s => (⟨(0, fun c => (F.obj.map (homOfLE c.le).op).hom s),
        fun c d h g _ => by
          rw [zero_smul, add_zero]
          exact ConcreteCategory.congr_hom (F.obj.map_comp (homOfLE c.le).op (homOfLE h).op) s⟩ :
            θ.extensionSections L U.unop)
      map_add' := fun s t => Subtype.ext (Prod.ext (add_zero 0).symm
        (funext fun c => map_add (F.obj.map (homOfLE c.le).op).hom s t))
      map_smul' := fun r s => Subtype.ext (Prod.ext (smul_zero r).symm
        (funext fun c => map_smul (F.obj.map (homOfLE c.le).op).hom r s)) }
  naturality U V i := ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext (Prod.ext rfl
    (funext fun c => (ConcreteCategory.congr_hom
      (F.obj.map_comp i (homOfLE c.le).op) s).symm)))

/-- The constant of a section of the extension. -/
def extensionToConstants : θ.extensionPresheaf L ⟶
    (Functor.const (Opens X.left)ᵒᵖ).obj (ModuleCat.of R R) where
  app U := ModuleCat.ofHom (LinearMap.fst R _ _ ∘ₗ (θ.extensionSections L U.unop).subtype)
  naturality _ _ _ := rfl

variable {θ L}

/-- The value at a restricted frame is the restriction of the value. -/
theorem extensionSections_restrict {U : X.left.Opens} {p} (hp : p ∈ θ.extensionSections L U)
    (c d : Frame L U) (h : d.support.1 ≤ c.support.1)
    (hd : d.vec = L.presheaf.map (homOfLE h).op c.vec) :
    p.2 d = (F.obj.map (homOfLE h).op).hom (p.2 c) := by
  rw [hp c d h 1 (by rw [Units.val_one, one_smul]; exact hd), ofMul_one, map_zero, smul_zero,
    add_zero]

/-- The supports of the frames of a line bundle cover every open. -/
theorem le_iSup_support (hL : HasFrames L) (U : X.left.Opens) :
    U ≤ ⨆ c : Frame L U, c.support.1 := fun _ hx => by
  obtain ⟨c, hc⟩ := hL.exists_frame hx
  exact Opens.mem_iSup.2 ⟨c, hc⟩

/-- A section of the extension over zero comes from a section of `F`. -/
theorem exists_constantsToExtension_eq (hL : HasFrames L) {U : X.left.Opens}
    (p : θ.extensionSections L U) (hp : p.1.1 = 0) :
    ∃ s : F.obj.obj (op U), ∀ c : Frame L U, (F.obj.map (homOfLE c.le).op).hom s = p.1.2 c := by
  have hres {V W T : X.left.Opens} (h : W ≤ V) (h' : T ≤ W) (s : F.obj.obj (op V)) :
      (F.obj.map (homOfLE h').op).hom ((F.obj.map (homOfLE h).op).hom s) =
        (F.obj.map (homOfLE (h'.trans h)).op).hom s :=
    (ConcreteCategory.congr_hom (F.obj.map_comp (homOfLE h).op (homOfLE h').op) s).symm
  have key : ∀ (c d : Frame L U) (T : X.left.Opens) (hc : T ≤ c.support.1) (hd : T ≤ d.support.1),
      (F.obj.map (homOfLE hc).op).hom (p.1.2 c) = (F.obj.map (homOfLE hd).op).hom (p.1.2 d) := by
    intro c d T hc hd
    refine TopCat.Sheaf.eq_of_locally_eq' F (fun W : {W : X.left.affineOpens // W.1 ≤ T} => W.1.1) T
      (fun W => homOfLE W.2) (fun z hz => ?_) _ _ fun W => ?_
    · obtain ⟨W, hW, hzW, hWle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hz
      exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hWle⟩, hzW⟩
    · refine (hres hc W.2 _).trans (Eq.trans ?_ (hres hd W.2 _).symm)
      let c' : Frame L U := c.restrict W.1 (W.2.trans hc) ((W.2.trans hc).trans c.le)
      let d' : Frame L U := d.restrict W.1 (W.2.trans hd) ((W.2.trans hd).trans d.le)
      obtain ⟨g, hg⟩ := IsFrame.exists_unit c'.isFrame d'.isFrame
      have h1 := p.2 c' d' le_rfl g (hg.trans (congrArg _
        (map_map_sections (W.2.trans hc) le_rfl c.vec).symm))
      rw [hp, zero_smul, add_zero] at h1
      exact (extensionSections_restrict p.2 c c' (W.2.trans hc) rfl).symm.trans
        ((ConcreteCategory.congr_hom (F.obj.map_id (op W.1.1)) _).symm.trans (h1.symm.trans
          (extensionSections_restrict p.2 d d' (W.2.trans hd) rfl)))
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' F (fun c : Frame L U => c.support.1) U
    (fun c => homOfLE c.le) (le_iSup_support hL U) p.1.2
      fun c d => key c d _ inf_le_left inf_le_right
  exact ⟨s, hs⟩

/-- Over a frame every constant lifts to a section of the extension. -/
theorem exists_extensionSections_fst_eq {U : X.left.Opens} (c : Frame L U) (r : R) :
    ∃ p : θ.extensionSections L c.support.1, p.1.1 = r := by
  choose g hg using fun d : Frame L c.support.1 =>
    IsFrame.exists_unit (c.isFrame.map d.le) d.isFrame
  refine ⟨⟨(r, fun d => r • θ.app d.support.1 (.ofMul (g d))), fun a b h u hab => ?_⟩, rfl⟩
  have e : g b = u * Units.map (X.left.presheaf.map (homOfLE h).op).hom.toMonoidHom (g a) := by
    refine Units.ext ((c.isFrame.map b.le b.support.1 le_rfl).1 ?_)
    show (g b : Γ(X.left, b.support.1)) • _ = (_ * _ : Γ(X.left, b.support.1)) • _
    rw [map_map_sections b.le le_rfl, ← hg b, hab, hg a, Scheme.Modules.map_smul,
      map_map_sections a.le h, mul_smul]
    rfl
  change r • θ.app b.support.1 (.ofMul (g b)) = (F.obj.map (homOfLE h).op).hom
    (r • θ.app a.support.1 (.ofMul (g a))) + r • θ.app b.support.1 (.ofMul u)
  rw [map_smul, θ.map_app h, ← smul_add, e, ofMul_mul, map_add, add_comm]

variable (θ L)

/-- The sequence `0 → F → E → R → 0` of presheaves, exact but for its end. -/
def presheafSequence : ShortComplex ((Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} R) :=
  ShortComplex.mk (θ.constantsToExtension L) (θ.extensionToConstants L) rfl

/-- The extension of the constant sheaf `R` by `F` given by a line bundle `L`: a section over the
constant `r` assigns to every frame `e` of `L` a section `φ(e)` of `F`, with
`φ(g e) = φ(e) + r θ(g)`. -/
def extension : ShortComplex (Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} R)) :=
  ShortComplex.mk
    (X₃ := (constantSheaf (Opens.grothendieckTopology X.left) _).obj (ModuleCat.of R R))
    ((sheafificationIso F).hom ≫ (presheafToSheaf _ _).map (θ.constantsToExtension L))
    ((presheafToSheaf _ _).map (θ.extensionToConstants L))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (((presheafToSheaf _ _).map_comp _ _).symm.trans ((congrArg _
        (θ.presheafSequence L).zero).trans ((presheafToSheaf _ _).map_zero _ _)))).trans comp_zero))

/-- The extension is the sequence of presheaves, made one of sheaves. -/
def extensionIso :
    θ.extension L ≅
      (θ.presheafSequence L).map (presheafToSheaf (Opens.grothendieckTopology X.left) _) :=
  ShortComplex.isoMk (sheafificationIso F) (Iso.refl _) (Iso.refl _) (Category.comp_id _).symm
    ((Category.id_comp _).trans (Category.comp_id _).symm)

variable {L}

/-- The sequence of presheaves is exact for a line bundle. -/
theorem presheafSequence_exact (hL : HasFrames L) : (θ.presheafSequence L).Exact := by
  refine WebsterWilliamson.exact_of_evaluation fun U => (ShortComplex.moduleCat_exact_iff _).2
    fun (p : θ.extensionSections L U.unop) hp => ?_
  obtain ⟨s, hs⟩ := exists_constantsToExtension_eq hL p hp
  exact ⟨s, Subtype.ext (Prod.ext (Eq.symm hp) (funext hs))⟩

/-- The values of a section of `F` at the frames determine it. -/
theorem mono_constantsToExtension (hL : HasFrames L) : Mono (θ.constantsToExtension L) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun U => (ModuleCat.mono_iff_injective _).2
    fun s t h => ?_
  exact TopCat.Sheaf.eq_of_locally_eq' F (fun c : Frame L U.unop => c.support.1) U.unop
    (fun c => homOfLE c.le) (le_iSup_support hL U.unop) s t fun c =>
      congrFun (congrArg (fun p : θ.extensionSections L U.unop => p.1.2) h) c

/-- The extension of a line bundle is exact. -/
theorem extension_shortExact (hL : HasFrames L) : (θ.extension L).ShortExact where
  exact := by
    have := θ.mono_constantsToExtension hL
    exact (ShortComplex.exact_iff_of_iso (θ.extensionIso L)).2
      ((θ.presheafSequence_exact hL).map_of_mono_of_preservesKernel _ this inferInstance)
  mono_f := by
    have := θ.mono_constantsToExtension hL
    exact mono_comp' (sheafificationIso F).isIso_hom.mono_of_iso ((presheafToSheaf _ _).map_mono _)
  epi_g := by
    have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.left)
        (θ.extensionToConstants L) := ⟨fun {U} r x hx => by
      obtain ⟨c, hc⟩ := hL.exists_frame hx
      obtain ⟨p, hp⟩ := exists_extensionSections_fst_eq (θ := θ) c r
      exact ⟨c.support.1, homOfLE c.le, ⟨p, hp⟩, hc⟩⟩
    have : Sheaf.IsLocallySurjective (θ.extension L).g :=
      (Presheaf.isLocallySurjective_presheafToSheaf_map_iff _ _).2 this
    exact Sheaf.epi_of_isLocallySurjective _

/-- The image in `H¹(X, F) = H²(X, F[-1])` of the class of a line bundle `L` in `H¹(X, O_X^×)` under
a homomorphism `θ : O_X^× → F`: the image of `1` under the connecting map of the extension of the
constant sheaf by `F` with the transition functions `θ(g)`, for `g` the changes of frame of `L`. -/
def lineClass (hL : HasFrames L) : (hypercohomology R X.left.toTopCat 2).obj
    ((sheafInDegree R X.left.toTopCat 1).obj F) :=
  (hypercohomologyδ R X.left.toTopCat
    (shortExact_map_sheafInDegree R X.left.toTopCat (θ.extension_shortExact hL) 1) 1 2 rfl).hom
      (oneClass R X.left.toTopCat 1)

end UnitsHom

end ClassicalLanglands

end
