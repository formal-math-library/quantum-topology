import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.Rigidity

/-!
# Locally isomorphic rigid bimodules are isomorphic

Let `T'` be a bimodule along `f : X ⟶ Y` whose automorphisms on the small irreducible opens are
the non-zero constants, on a space whose irreducible components are open. A bimodule locally
isomorphic to `T'` is isomorphic to it. This identifies the transfer bimodules of a composite, and
the top cohomology of `Hom` out of a transfer bimodule, without formulas.

## Main results

* `ClassicalLanglands.RelativeBimodule.nonempty_isoOn_top_of_local`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {T T' : RelativeBimodule f S R}

/-- Two sections of a bimodule that is a sheaf agree if they do on the members of a cover. -/
lemma res_ext (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf) {V : Opens X} {ι : Type u}
    (W : ι → Opens X) (hW : ∀ i, W i ≤ V) (hcov : ∀ x ∈ V, ∃ i, x ∈ W i)
    {a b : T.carrier.obj (op V)}
    (h : ∀ i, T.res (homOfLE (hW i)) a = T.res (homOfLE (hW i)) b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨T.carrier.presheaf, hT⟩ : TopCat.Sheaf AddCommGrpCat X) W V
    (fun i => homOfLE (hW i)) (fun x hx => Opens.mem_iSup.2 (hcov x hx)) a b h

namespace IsoOn

variable {ι : Type u} {U : ι → Opens X} (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf)
  (sf : ∀ i, IsoOn T T' (U i))
  (hsf : ∀ i j, (sf i).restrict (inf_le_left : U i ⊓ U j ≤ U i) =
    (sf j).restrict inf_le_right)

include hsf in
lemma app_eq_app {i j : ι} {W : Opens X} (hi : W ≤ U i) (hj : W ≤ U j)
    (t : T.carrier.obj (op W)) : (sf i).app W hi t = (sf j).app W hj t :=
  congrArg (fun e : IsoOn T T' (U i ⊓ U j) => e.app W (le_inf hi hj) t) (hsf i j)

include hT' hsf in
lemma existsUnique_glue {V : Opens X} (hV : V ≤ iSup U) (t : T.carrier.obj (op V)) :
    ∃! a : T'.carrier.obj (op V), ∀ i, T'.res (homOfLE (inf_le_left : V ⊓ U i ≤ V)) a =
      (sf i).app (V ⊓ U i) inf_le_right (T.res (homOfLE inf_le_left) t) := by
  have hcov : ∀ x ∈ V, ∃ i, x ∈ V ⊓ U i := fun x hx =>
    (Opens.mem_iSup.1 (hV hx)).imp fun _ hi => ⟨hx, hi⟩
  refine TopCat.Sheaf.existsUnique_gluing'
    (⟨T'.carrier.presheaf, hT'⟩ : TopCat.Sheaf AddCommGrpCat X) (fun i => V ⊓ U i) V
    (fun i => homOfLE inf_le_left) (fun x hx => Opens.mem_iSup.2 (hcov x hx))
    (fun i => (sf i).app (V ⊓ U i) inf_le_right (T.res (homOfLE inf_le_left) t)) fun i j => ?_
  change T'.res (Opens.infLELeft _ _) _ = T'.res (Opens.infLERight _ _) _
  rw [← (sf i).app_res, ← (sf j).app_res, ← T.res_comp, ← T.res_comp]
  exact app_eq_app sf hsf _ _ _

/-- The glued map on the sections over `V`. -/
def glueApp {V : Opens X} (hV : V ≤ iSup U) (t : T.carrier.obj (op V)) :
    T'.carrier.obj (op V) :=
  (existsUnique_glue hT' sf hsf hV t).exists.choose

lemma glueApp_spec {V : Opens X} (hV : V ≤ iSup U) (t : T.carrier.obj (op V)) (i : ι) :
    T'.res (homOfLE (inf_le_left : V ⊓ U i ≤ V)) (glueApp hT' sf hsf hV t) =
      (sf i).app (V ⊓ U i) inf_le_right (T.res (homOfLE inf_le_left) t) :=
  (existsUnique_glue hT' sf hsf hV t).exists.choose_spec i

lemma res_glueApp {V : Opens X} (hV : V ≤ iSup U) (t : T.carrier.obj (op V)) {W : Opens X}
    (hW : W ≤ V) (i : ι) (hi : W ≤ U i) :
    T'.res (homOfLE hW) (glueApp hT' sf hsf hV t) = (sf i).app W hi (T.res (homOfLE hW) t) := by
  have e : (homOfLE hW : W ⟶ V) = homOfLE (le_inf hW hi) ≫ homOfLE inf_le_left :=
    Subsingleton.elim _ _
  rw [e, T'.res_comp, glueApp_spec, ← (sf i).app_res,
    ← T.res_comp]

include hT' in
lemma glue_ext {V : Opens X} (hV : V ≤ iSup U) {a b : T'.carrier.obj (op V)}
    (h : ∀ i (W : Opens X) (hW : W ≤ V), W ≤ U i →
      T'.res (homOfLE hW) a = T'.res (homOfLE hW) b) : a = b :=
  res_ext hT' (fun i => V ⊓ U i) (fun _ => inf_le_left)
    (fun _ hx => (Opens.mem_iSup.1 (hV hx)).imp fun _ hi => ⟨hx, hi⟩)
    fun i => h i _ inf_le_left inf_le_right

end IsoOn

open IsoOn in
/-- The isomorphisms between two bimodules that are sheaves glue uniquely. -/
theorem existsUnique_isoOn_gluing (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
    (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf) {ι : Type u} {U : ι → Opens X}
    (sf : ∀ i, IsoOn T T' (U i))
    (hsf : ∀ i j, (sf i).restrict (inf_le_left : U i ⊓ U j ≤ U i) =
      (sf j).restrict inf_le_right) :
    ∃! e : IsoOn T T' (iSup U), ∀ i, e.restrict (le_iSup U i) = sf i := by
  have hsf' : ∀ i j, ((sf i).symm).restrict (inf_le_left : U i ⊓ U j ≤ U i) =
      ((sf j).symm).restrict inf_le_right := fun i j =>
    congrArg IsoOn.symm (hsf i j)
  let g := fun {V : Opens X} (hV : V ≤ iSup U) => glueApp hT' sf hsf hV
  let g' := fun {V : Opens X} (hV : V ≤ iSup U) => glueApp hT (fun i => (sf i).symm) hsf' hV
  have hg := fun {V : Opens X} (hV : V ≤ iSup U) => res_glueApp hT' sf hsf hV
  have hg' := fun {V : Opens X} (hV : V ≤ iSup U) =>
    res_glueApp hT (fun i => (sf i).symm) hsf' hV
  refine ⟨{
    app := fun V hV =>
      { toFun := g hV
        invFun := g' hV
        left_inv := fun t => glue_ext hT hV fun i W hW hi => by
          rw [hg' hV _ hW i hi, hg hV _ hW i hi, IsoOn.symm_app, AddEquiv.symm_apply_apply]
        right_inv := fun t => glue_ext hT' hV fun i W hW hi => by
          rw [hg hV _ hW i hi, hg' hV _ hW i hi, IsoOn.symm_app, AddEquiv.apply_symm_apply]
        map_add' := fun a b => glue_ext hT' hV fun i W hW hi => by
          rw [map_add, hg hV _ hW i hi, hg hV _ hW i hi, hg hV _ hW i hi, map_add, map_add] }
    app_res := fun {V V'} j hV t => glue_ext hT' (j.le.trans hV) fun i W hW hi => by
      change T'.res _ (g (j.le.trans hV) _) = T'.res _ (T'.res j (g hV t))
      rw [hg (j.le.trans hV) _ hW i hi, ← T.res_comp, ← T'.res_comp]
      exact (hg hV t (hW.trans j.le) i hi).symm
    app_smul := fun {V} hV s t => glue_ext hT' hV fun i W hW hi => by
      change T'.res _ (g hV _) = T'.res _ (s • g hV t)
      rw [T'.res_smul, hg hV _ hW i hi, hg hV _ hW i hi, T.res_smul, (sf i).app_smul hi]
    app_act := fun {V} hV {O} h r t => glue_ext hT' hV fun i W hW hi => by
      change T'.res _ (g hV _) = T'.res _ (T'.act h _ (g hV t))
      rw [T'.res_act, hg hV _ hW i hi, hg hV _ hW i hi, T.res_act, (sf i).app_act hi] },
    fun i => ?_, fun e he => ?_⟩
  · ext V hV t
    change g (hV.trans (le_iSup U i)) t = _
    conv_lhs => rw [← T'.res_id (g (hV.trans (le_iSup U i)) t)]
    exact (hg _ t le_rfl i hV).trans (congrArg _ (T.res_id t))
  · ext V hV t
    refine glue_ext hT' hV fun i W hW hi => ?_
    change _ = T'.res _ (g hV t)
    rw [hg hV t hW i hi, ← e.app_res (homOfLE hW) hV t]
    exact congrArg (fun e' : IsoOn T T' (U i) => e'.app W hi (T.res (homOfLE hW) t)) (he i)

variable (T T') in
/-- The sheaf of isomorphisms of two bimodules that are sheaves. -/
def isoSheaf (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
    (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf) :
    TopCat.Sheaf (Type u) X where
  obj :=
    { obj := fun U => IsoOn T T' U.unop
      map := fun i => TypeCat.ofHom fun e => e.restrict i.unop.le }
  property := by
    refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).2 fun ι U sf hsf => ?_
    exact existsUnique_isoOn_gluing hT hT' sf hsf

variable {k : Type u} [Field k] (β : k →+* S.obj (op ⊤))

/-- A constant, on `V`. -/
abbrev constantOn (V : Opens X) : k →+* S.obj (op V) :=
  (S.map (homOfLE le_top : V ⟶ ⊤).op).hom.comp β

variable (hβ : ∀ (V : Opens X) (c : k) (s : S.obj (op V)), Commute (constantOn β V c) s)

/-- Multiplication by a non-zero constant. -/
def IsoOn.scalar (c : kˣ) (U : Opens X) : IsoOn T' T' U where
  app V _ := AddEquiv.mk' ⟨fun t => constantOn β V c • t, fun t => constantOn β V ↑c⁻¹ • t,
    fun t => by simp [smul_smul, ← map_mul], fun t => by simp [smul_smul, ← map_mul]⟩
    fun _ _ => smul_add _ _ _
  app_res {V V'} i _ t := by
    change constantOn β V' c • T'.res i t = T'.res i (constantOn β V c • t)
    rw [T'.res_smul, show (S.map i.op).hom (constantOn β V c) = constantOn β V' c from
      congr($((S.map_comp (homOfLE (le_top : V ≤ ⊤)).op i.op).symm) (β c))]
  app_smul {V} _ s t := by
    change constantOn β V c • s • t = s • constantOn β V c • t
    rw [smul_smul, smul_smul, (hβ V c s).eq]
  app_act _ _ h r t := ((T'.act h (MulOpposite.op r)).map_smul _ t).symm

include hβ in
/-- **Locally isomorphic rigid bimodules are isomorphic.** On a space with open irreducible
components it suffices that near every point the automorphisms of `T'` on each non-empty
irreducible open are the non-zero constants, each once. -/
theorem nonempty_isoOn_top_of_local (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
    (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf)
    (hopen : ∀ Z ∈ irreducibleComponents X, IsOpen Z)
    (hloc : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ Nonempty (IsoOn T T' U))
    (hrigid : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∀ U ≤ W, IsPreirreducible (U : Set X) →
      (U : Set X).Nonempty → ∀ a : IsoOn T' T' U, ∃! c : kˣ, a = IsoOn.scalar β hβ c U) :
    Nonempty (IsoOn T T' ⊤) := by
  let F := isoSheaf T T' hT hT'
  let _ : ∀ U : Opens X, MulAction kˣ (F.1.obj (op U)) := fun U =>
    { smul := fun c (e : IsoOn T T' U) => e.trans (IsoOn.scalar β hβ c U)
      one_smul := fun (e : IsoOn T T' U) => by
        refine IsoOn.ext (funext fun V => funext fun hV => AddEquiv.ext fun t => ?_)
        change constantOn β V ↑(1 : kˣ) • e.app V hV t = e.app V hV t
        rw [Units.val_one, map_one, one_smul]
      mul_smul := fun c c' (e : IsoOn T T' U) => by
        refine IsoOn.ext (funext fun V => funext fun hV => AddEquiv.ext fun t => ?_)
        change constantOn β V ↑(c * c') • e.app V hV t =
          constantOn β V ↑c • constantOn β V ↑c' • e.app V hV t
        rw [Units.val_mul, map_mul, mul_smul] }
  refine F.nonempty_sections_of_torsor (C := kˣ) hopen hloc (fun U V i c s => rfl)
    fun U hU hUne s => ?_
  let e : IsoOn T T' U := s
  suffices h : ∀ a : IsoOn T' T' U, ∃! c : kˣ, a = IsoOn.scalar β hβ c U by
    have hc : ∀ (c : kˣ) (e' : IsoOn T T' U), e.trans (IsoOn.scalar β hβ c U) = e' ↔
        e.symm.trans e' = IsoOn.scalar β hβ c U := fun c e' => by
      constructor
      · rintro rfl
        refine IsoOn.ext (funext fun V => funext fun hV => AddEquiv.ext fun t => ?_)
        simp
      · intro h
        rw [← h]
        refine IsoOn.ext (funext fun V => funext fun hV => AddEquiv.ext fun t => ?_)
        simp
    refine ⟨fun c c' hcc => ?_, fun e' => ?_⟩
    · exact (h _).unique ((hc c _).1 rfl) ((hc c' _).1 hcc.symm)
    · obtain ⟨c, hc', -⟩ := h (e.symm.trans e')
      exact ⟨c, (hc c e').2 hc'⟩
  intro a
  choose W hxW hW using hrigid
  have hU' : ∀ x, IsPreirreducible ((U ⊓ W x : Opens X) : Set X) := fun x =>
    hU.open_subset (U ⊓ W x).isOpen Set.inter_subset_left
  have key : ∀ x ∈ U, ∃! c : kˣ, a.restrict (inf_le_left : U ⊓ W x ≤ U) =
      IsoOn.scalar β hβ c _ := fun x hx =>
    hW x _ inf_le_right (hU' x) ⟨x, hx, hxW x⟩ _
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨c, hc, hcu⟩ := key x₀ hx₀
  refine ⟨c, ?_, fun c' hc' => hcu c'
    (congrArg (fun b : IsoOn T' T' U => b.restrict (inf_le_left : U ⊓ W x₀ ≤ U)) hc')⟩
  refine IsoOn.ext (funext fun V => funext fun hV => AddEquiv.ext fun t => ?_)
  refine res_ext hT' (fun x : {x // x ∈ V} => V ⊓ W x.1) (fun _ => inf_le_left)
    (fun x hx => ⟨⟨x, hx⟩, hx, hxW x⟩) fun x => ?_
  obtain ⟨c', hc', -⟩ := key x.1 (hV x.2)
  have hcc : c' = c := by
    obtain ⟨y, hy⟩ := hU (U ⊓ W x.1 : Opens X) (U ⊓ W x₀ : Opens X) (Opens.isOpen _)
      (Opens.isOpen _)
      ⟨x.1, hV x.2, hV x.2, hxW x.1⟩ ⟨x₀, hx₀, hx₀, hxW x₀⟩
    let O : Opens X := (U ⊓ W x.1) ⊓ (U ⊓ W x₀)
    exact (hW x₀ O (inf_le_right.trans inf_le_right)
      (hU.open_subset O.isOpen fun z hz => hz.1.1) ⟨y, hy.2⟩
      (a.restrict (inf_le_left.trans inf_le_left))).unique
        (congrArg (fun b : IsoOn T' T' (U ⊓ W x.1) =>
          b.restrict (inf_le_left : O ≤ U ⊓ W x.1)) hc')
        (congrArg (fun b : IsoOn T' T' (U ⊓ W x₀) =>
          b.restrict (inf_le_right : O ≤ U ⊓ W x₀)) hc)
  have hle : V ⊓ W x.1 ≤ U ⊓ W x.1 := inf_le_inf_right _ hV
  refine (a.app_res _ hV t).symm.trans ?_
  refine Eq.trans ?_ ((IsoOn.scalar β hβ c U).app_res (homOfLE inf_le_left) hV t)
  exact congrArg (fun b : IsoOn T' T' (U ⊓ W x.1) => b.app (V ⊓ W x.1) hle
    (T'.res (homOfLE inf_le_left) t)) (hc'.trans (congrArg (fun c => IsoOn.scalar β hβ c _) hcc))

end ClassicalLanglands.RelativeBimodule
