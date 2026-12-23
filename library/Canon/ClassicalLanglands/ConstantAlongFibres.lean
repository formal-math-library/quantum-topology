import Canon.ClassicalLanglands.ConnectionAlong
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The functions constant along the fibres

For a map `q : Z ⟶ S` the functions on `Z` which locally are pulled back from `S` form a sheaf of
subrings `pulledBackSheaf q` of `O_Z`, the image of `q⁻¹O_S`. Sheaves of modules over it are
pushed forward to `O_S`-modules.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ClassicalLanglands

variable {Z S : Scheme.{u}} (q : Z ⟶ S)

/-- A function on an open of `Z` is locally pulled back from `S`. -/
def IsPulledBack {V : Z.Opens} (f : Γ(Z, V)) : Prop :=
  ∀ z ∈ V, ∃ (W : S.Opens) (V' : Z.Opens) (hV : V' ≤ V) (hW : V' ≤ q ⁻¹ᵁ W),
    z ∈ V' ∧ ∃ r : Γ(S, W), Z.presheaf.map (homOfLE hV).op f = q.appLE W V' hW r

lemma pulledBack_shrink {V V' V₂ : Z.Opens} {W W₂ : S.Opens} (hV : V' ≤ V) (hW : V' ≤ q ⁻¹ᵁ W)
    {f : Γ(Z, V)} {r : Γ(S, W)}
    (hr : Z.presheaf.map (homOfLE hV).op f = q.appLE W V' hW r)
    (hV₂ : V₂ ≤ V') (hW₂ : W₂ ≤ W) (h : V₂ ≤ q ⁻¹ᵁ W₂) :
    Z.presheaf.map (homOfLE (hV₂.trans hV)).op f =
      q.appLE W₂ V₂ h (S.presheaf.map (homOfLE hW₂).op r) :=
  calc Z.presheaf.map (homOfLE (hV₂.trans hV)).op f
      = Z.presheaf.map (homOfLE hV₂).op (Z.presheaf.map (homOfLE hV).op f) :=
        ConcreteCategory.congr_hom (Z.presheaf.map_comp (homOfLE hV).op (homOfLE hV₂).op) f
    _ = (q.appLE W V' hW ≫ Z.presheaf.map (homOfLE hV₂).op) r := congrArg _ hr
    _ = (S.presheaf.map (homOfLE hW₂).op ≫ q.appLE W₂ V₂ h) r := by
        rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- The subring of the functions locally pulled back from `S`. -/
def pulledBackSubring (V : Z.Opens) : Subring Γ(Z, V) where
  carrier := {f | IsPulledBack q f}
  one_mem' z hz := ⟨⊤, V, le_rfl, fun _ _ => trivial, hz, 1, by simp⟩
  zero_mem' z hz := ⟨⊤, V, le_rfl, fun _ _ => trivial, hz, 0, by simp⟩
  neg_mem' {f} hf z hz := by
    obtain ⟨W, V', hV, hW, hz', r, hr⟩ := hf z hz
    exact ⟨W, V', hV, hW, hz', -r, by rw [map_neg, map_neg, hr]⟩
  add_mem' {f g} hf hg z hz := by
    obtain ⟨W, V', hV, hW, hz', r, hr⟩ := hf z hz
    obtain ⟨W₁, V₁, hV₁, hW₁, hz₁, r₁, hr₁⟩ := hg z hz
    refine ⟨W ⊓ W₁, V' ⊓ V₁, inf_le_left.trans hV, fun y hy => ⟨hW hy.1, hW₁ hy.2⟩,
      ⟨hz', hz₁⟩, S.presheaf.map (homOfLE inf_le_left).op r +
        S.presheaf.map (homOfLE inf_le_right).op r₁, ?_⟩
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (pulledBack_shrink q hV hW hr inf_le_left inf_le_left _)
      (pulledBack_shrink q hV₁ hW₁ hr₁ inf_le_right inf_le_right _)
  mul_mem' {f g} hf hg z hz := by
    obtain ⟨W, V', hV, hW, hz', r, hr⟩ := hf z hz
    obtain ⟨W₁, V₁, hV₁, hW₁, hz₁, r₁, hr₁⟩ := hg z hz
    refine ⟨W ⊓ W₁, V' ⊓ V₁, inf_le_left.trans hV, fun y hy => ⟨hW hy.1, hW₁ hy.2⟩,
      ⟨hz', hz₁⟩, S.presheaf.map (homOfLE inf_le_left).op r *
        S.presheaf.map (homOfLE inf_le_right).op r₁, ?_⟩
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) (pulledBack_shrink q hV hW hr inf_le_left inf_le_left _)
      (pulledBack_shrink q hV₁ hW₁ hr₁ inf_le_right inf_le_right _)

lemma isPulledBack_restrict {V V₀ : Z.Opens} (i : V₀ ≤ V) {f : Γ(Z, V)}
    (hf : IsPulledBack q f) : IsPulledBack q (Z.presheaf.map (homOfLE i).op f) := by
  intro z hz
  obtain ⟨W, V', hV, hW, hz', r, hr⟩ := hf z (i hz)
  refine ⟨W, V' ⊓ V₀, inf_le_right, inf_le_left.trans hW, ⟨hz', hz⟩, r, ?_⟩
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (Scheme.Hom.appLE_map q hW
    (homOfLE (inf_le_left : V' ⊓ V₀ ≤ V')).op) r))
  rw [CommRingCat.comp_apply, ← hr]
  exact (ConcreteCategory.congr_hom (Z.presheaf.map_comp (homOfLE i).op
    (homOfLE (inf_le_right : V' ⊓ V₀ ≤ V₀)).op) f).symm.trans
      (ConcreteCategory.congr_hom (Z.presheaf.map_comp (homOfLE hV).op
        (homOfLE (inf_le_left : V' ⊓ V₀ ≤ V')).op) f)

lemma app_mem_pulledBackSubring (W : S.Opens) (r : Γ(S, W)) :
    q.app W r ∈ pulledBackSubring q (q ⁻¹ᵁ W) := fun _ hz =>
  ⟨W, q ⁻¹ᵁ W, le_rfl, le_rfl, hz, r, by
    rw [Scheme.Hom.appLE_eq_app]
    exact ConcreteCategory.congr_hom (Z.presheaf.map_id _) (q.app W r)⟩

/-- The presheaf of rings of the functions locally pulled back from `S`. -/
def pulledBackPresheaf : TopCat.Presheaf RingCat.{u} Z.toTopCat where
  obj V := RingCat.of (pulledBackSubring q V.unop)
  map {V V'} i := RingCat.ofHom (RingHom.restrict (Z.presheaf.map i).hom _ _
    fun _ hf => isPulledBack_restrict q i.unop.le hf)
  map_id V := by ext f; exact ConcreteCategory.congr_hom (Z.presheaf.map_id V) f.1
  map_comp i j := by ext f; exact ConcreteCategory.congr_hom (Z.presheaf.map_comp i j) f.1

theorem pulledBackPresheaf_isSheaf : (pulledBackPresheaf q).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  obtain ⟨s, hs, hu⟩ := Z.sheaf.existsUnique_gluing U (fun i => (sf i).1)
    fun i j => congrArg Subtype.val (hsf i j)
  have hmem : IsPulledBack q s := by
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hz
    obtain ⟨W, V', hV, hW, hz', r, hr⟩ := (sf i).2 z hi
    refine ⟨W, V', hV.trans (le_iSup U i), hW, hz', r, ?_⟩
    rw [← hr]
    exact (ConcreteCategory.congr_hom (Z.presheaf.map_comp (Opens.leSupr U i).op
      (homOfLE hV).op) s).trans (congrArg (fun g => Z.presheaf.map (homOfLE hV).op g) (hs i))
  exact ⟨⟨s, hmem⟩, fun i => Subtype.ext (hs i),
    fun t ht => Subtype.ext (hu t.1 fun i => congrArg Subtype.val (ht i))⟩

/-- The sheaf of rings of the functions on `Z` which are locally pulled back from `S`: the image
of `q⁻¹O_S` in `O_Z`. Relative de Rham complexes along the fibres of `q` are linear over it.

See more: standard textbooks
Convention: this is the image of `q⁻¹O_S` for every `q`. It is `q⁻¹O_S` itself only when the stalk maps of `q` are injective, as for flat `q`, among them the projections of products over a field; otherwise it is a proper quotient of `q⁻¹O_S`. -/
def pulledBackSheaf : Sheaf (Opens.grothendieckTopology Z) RingCat.{u} :=
  ⟨pulledBackPresheaf q, pulledBackPresheaf_isSheaf q⟩

/-- The inclusion into the functions on `Z`. -/
def pulledBackInclusion : pulledBackSheaf q ⟶ Z.ringCatSheaf :=
  ⟨{ app := fun V => RingCat.ofHom (pulledBackSubring q V.unop).subtype
     naturality := fun _ _ _ => rfl }⟩

/-- Pullback of functions from `S`, into the sheaf of functions locally pulled back. -/
def toPushforwardPulledBack :
    S.ringCatSheaf ⟶ ((Opens.map q.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology Z)).obj (pulledBackSheaf q) :=
  ⟨{ app := fun W => RingCat.ofHom (RingHom.codRestrict (q.app W.unop).hom _
        fun r => app_mem_pulledBackSubring q W.unop r)
     naturality := fun W W' i => by
      ext r
      exact Subtype.ext (congrArg (fun g => g r) (q.naturality i)) }⟩

/-- The pushforward of sheaves of modules over the pulled-back functions to `O_S`-modules. -/
def relativePushforward : SheafOfModules.{u} (pulledBackSheaf q) ⥤ S.Modules :=
  SheafOfModules.pushforward (toPushforwardPulledBack q)

end ClassicalLanglands
