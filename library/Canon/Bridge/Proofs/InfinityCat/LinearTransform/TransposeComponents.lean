import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FamilyValuesAt
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleActionMap
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransformationAction
import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeTranspose

/-!
# The components of transposes into an integral transform

Let `F` be a linear functor from `A` to `B`, both tensored over `A`, `H` one from `A` to `C`, and
`ν` a transformation from `H` to `F` followed by the integral transform with kernel `x`.  At a
face pair with faces a unit `v₀` and `v₁`, and a map `ε : F v₁ ⟶ b` universal as `v₁` varies, the
component of `ν` at `v₁` followed by the value at `ε` is invertible when `ν` is universal at `v₀`
as the kernel varies, the value of `F` at `v₀` is dualisable, and the exchange and projection maps
are invertible (Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Theorem 4.14).

## Main results

* `InfinityCat.transformFamily.entryColours_square`: the square of entries commutes.
* `InfinityCat.transformFamily.isIso_transpose_component`: the component is invertible.
-/

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open Functor.OplaxMonoidal (δ)

namespace InfinityCat

section Algebra

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]

/-- The two laws of a family and of two images, assembled. -/
private theorem assemble {pcv pgr pr pc qba qgr qn P₁ P₀ W₁ W₀ U₁ U₀ EH ET Eψ x : M}
    {h₁ : pcv = P₁} {h₀ : pc = P₀} {k₁ : qba = U₁} {k₀ : qn = U₀} {q₁ : U₁ = qba}
    {q₀ : U₀ = qn} {hH : pgr = EH} {hψ : qgr = Eψ} {hHT : EH = ET} {hTψ : ET = Eψ}
    {hr : pgr = pr} {he : pr = qgr} {l₁ : P₁ ⟶ W₁} {l₀ : P₀ ⟶ W₀} {aT : W₁ ⟶ ET ⊗ W₀}
    {aH : P₁ ⟶ EH ⊗ P₀} {aψ : U₁ ⟶ Eψ ⊗ U₀} {w₁ : W₁ ⟶ U₁ ⊗ x} {w₀ : W₀ ⟶ U₀ ⊗ x}
    {pa : pcv ⟶ pgr ⊗ pc} {qa : qba ⟶ qgr ⊗ qn}
    (e₁ : l₁ ≫ aT = aH ≫ (eqToHom hHT ⊗ₘ l₀))
    (e₂ : aT ≫ eqToHom hTψ ▷ W₀ ≫ Eψ ◁ w₀ = w₁ ≫ aψ ▷ x ≫ (α_ _ _ _).hom)
    (e₃ : pa ≫ (eqToHom hH ⊗ₘ eqToHom h₀) = eqToHom h₁ ≫ aH)
    (e₄ : qa ≫ (eqToHom hψ ⊗ₘ eqToHom k₀) = eqToHom k₁ ≫ aψ) :
    (eqToHom h₁ ≫ l₁ ≫ w₁ ≫ eqToHom q₁ ▷ x) ≫ qa ▷ x ≫ (α_ _ _ _).hom =
      pa ≫ eqToHom hr ▷ pc ≫
        (eqToHom he ⊗ₘ (eqToHom h₀ ≫ l₀ ≫ w₀ ≫ eqToHom q₀ ▷ x)) := by
  subst h₁ h₀ k₁ k₀ hH hHT hTψ hr he
  simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.comp_id,
    id_whiskerRight] at e₁ e₂ e₃ e₄ ⊢
  subst e₃ e₄
  rw [Category.assoc, ← e₂, reassoc_of% e₁, id_tensorHom, id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp]

/-- Two squares of actions compose. -/
private theorem comp_squares {X₁ Y₁ Z₁ X₀ Y₀ Z₀ E₁ E₂ E₃ : M} {m : X₁ ⟶ Y₁} {m' : Y₁ ⟶ Z₁}
    {aX : X₁ ⟶ E₁ ⊗ X₀} {aY : Y₁ ⟶ E₂ ⊗ Y₀} {aZ : Z₁ ⟶ E₃ ⊗ Z₀} {n : X₀ ⟶ Y₀} {n' : Y₀ ⟶ Z₀}
    {h : E₁ = E₂} {h' : E₂ = E₃} (e : m ≫ aY = aX ≫ (eqToHom h ⊗ₘ n))
    (e' : m' ≫ aZ = aY ≫ (eqToHom h' ⊗ₘ n')) :
    (m ≫ m') ≫ aZ = aX ≫ (eqToHom (h.trans h') ⊗ₘ (n ≫ n')) := by
  subst h h'
  rw [Category.assoc, e', reassoc_of% e, tensorHom_comp_tensorHom, eqToHom_refl,
    Category.id_comp]

/-- The value at a map to the target, assembled. -/
private theorem finish {P₁ W₁ Wb U₁ Ub qv qb x pcv : M} {h : pcv = P₁} {l : P₁ ⟶ W₁}
    {t : W₁ ⟶ Wb} {w₁ : W₁ ⟶ U₁ ⊗ x} {wb : Wb ⟶ Ub ⊗ x} {u : U₁ ⟶ Ub} {v : qv ⟶ qb}
    {h₁ : U₁ = qv} {hb : Ub = qb} (e : t ≫ wb = w₁ ≫ u ▷ x)
    (hu : u = eqToHom h₁ ≫ v ≫ eqToHom hb.symm) :
    eqToHom h ≫ (l ≫ t) ≫ wb ≫ eqToHom hb ▷ x =
      (eqToHom h ≫ l ≫ w₁ ≫ eqToHom h₁ ▷ x) ≫ v ▷ x := by
  subst h h₁ hb hu
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_whiskerRight] at e ⊢
  rw [Category.assoc, e, Category.assoc]

omit [MonoidalCategory M] in
/-- An identity and its inverse in the middle of a composite cancel. -/
private theorem eqToHom_middle {W X Y Z Y' : M} {h : W = X} {f : X ⟶ Y} {k : Y = Y'}
    {k' : Y' = Y} {g : Y ⟶ Z} :
    (eqToHom h ≫ f ≫ eqToHom k) ≫ eqToHom k' ≫ g = eqToHom h ≫ f ≫ g := by
  subst h k
  simp

variable {N : Type u₂} [Category.{v₂} N] [MonoidalCategory N] (P : N ⥤ M) [P.Monoidal]

/-- An identity on the first factor passes the comparison. -/
private theorem map_comp_δ {X a a' c : N} (k : X ⟶ a ⊗ c) (h : a = a') :
    P.map (k ≫ eqToHom h ▷ c) ≫ δ P a' c =
      (P.map k ≫ δ P a c) ≫ eqToHom (congrArg P.obj h) ▷ P.obj c := by
  subst h
  simp

end Algebra

section Transport

variable {UC : Type u₁} [Category.{v₁} UC] {CC : Type u₂} [Category.{v₂} CC]
  {UE : Type u₃} [Category.{v₃} UE] {CE : Type u₄} [Category.{v₄} CE]
  {MC : UC ⥤ CC} {P : CC ⥤ CE} {Φ : UC ⥤ UE} {ME : UE ⥤ CE}

/-- A functor identified with another along equivalences, at a composite. -/
private theorem map_map_comp_eq (hcomm : MC ⋙ P = Φ ⋙ ME) {X r : UC} (z : X ⟶ r) {Y : CE}
    {t : UE} {k : Φ.obj r ⟶ t} (w : ME.obj t ⟶ Y) :
    P.map (MC.map z) ≫ eqToHom (Functor.congr_obj hcomm r) ≫ ME.map k ≫ w =
      eqToHom (Functor.congr_obj hcomm X) ≫ ME.map (Φ.map z ≫ k) ≫ w := by
  have h := Functor.congr_hom hcomm z
  simp only [Functor.comp_map] at h
  rw [h, ME.map_comp]
  simp

/-- A universal map stays universal along equivalences. -/
private theorem bijective_of_equivalences [MC.IsEquivalence] [ME.IsEquivalence]
    (hcomm : MC ⋙ P = Φ ⋙ ME) {r : UC} {t : UE} {k : Φ.obj r ⟶ t}
    (hk : ∀ V, Function.Bijective fun z : V ⟶ r => Φ.map z ≫ k) {Y : CE} (w : ME.obj t ≅ Y)
    (V : CC) : Function.Bijective fun z : V ⟶ MC.obj r =>
      P.map z ≫ eqToHom (Functor.congr_obj hcomm r) ≫ ME.map k ≫ w.hom := by
  let X := MC.objPreimage V
  let i : MC.obj X ≅ V := MC.objObjPreimageIso V
  let ff := Functor.FullyFaithful.ofFullyFaithful MC
  let fe := Functor.FullyFaithful.ofFullyFaithful ME
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    ((P.mapIso i).homFromEquiv.bijective.comp
      ((eqToIso (Functor.congr_obj hcomm X)).symm.homFromEquiv.bijective.comp
        (w.homToEquiv.bijective.comp (fe.homEquiv.bijective.comp
          ((hk X).comp (ff.homEquiv.symm.bijective.comp i.symm.homFromEquiv.bijective))))))
  simp only [Function.comp_apply, Iso.homFromEquiv_apply, Iso.homToEquiv_apply, Iso.symm_inv,
    Functor.mapIso_inv, eqToIso.hom]
  change P.map i.inv ≫ eqToHom _ ≫ ME.map (Φ.map (ff.preimage (i.hom ≫ z)) ≫ k) ≫ w.hom = _
  rw [← map_map_comp_eq hcomm, Functor.FullyFaithful.map_preimage, ← P.map_comp_assoc,
    Iso.inv_hom_id_assoc]

/-- The image of a map of the fibre, moved along an identification. -/
private theorem map_eq_conj {F G : UC ⥤ CC} (hcomm : F = G) {X Y : UC} (z : X ⟶ Y) :
    G.map z = eqToHom (Functor.congr_obj hcomm X).symm ≫ F.map z ≫
      eqToHom (Functor.congr_obj hcomm Y) := by
  subst hcomm
  simp

/-- A square of naturality, after a map. -/
private theorem map_comp_naturality {Φ : UC ⥤ UE} {R : UE ⥤ UC} {X : UC} {Y Y' : UE}
    (a : X ⟶ R.obj Y) {m : Y ⟶ Y'} {k : Φ.obj (R.obj Y) ⟶ Y} {k' : Φ.obj (R.obj Y') ⟶ Y'}
    (e : Φ.map (R.map m) ≫ k' = k ≫ m) :
    Φ.map (a ≫ R.map m) ≫ k' = (Φ.map a ≫ k) ≫ m := by
  rw [Φ.map_comp, Category.assoc, e, Category.assoc]

end Transport

section Kernel

variable {UK : Type u₁} [Category.{v₁} UK] {UE : Type u₂} [Category.{v₂} UE]
  {CE : Type u₃} [Category.{v₃} CE] [MonoidalCategory CE] {AE : UK ⥤ CE} {G : UK ⥤ UE}
  {ME : UE ⥤ CE}

/-- A map universal in the kernel stays universal among the maps into tensor products. -/
private theorem bijective_whiskerLeft [AE.IsEquivalence] [ME.IsEquivalence] {n : CE}
    (ω : ∀ K, ME.obj (G.obj K) ≅ n ⊗ AE.obj K)
    (hω : ∀ {K K'} (z : K ⟶ K'), ME.map (G.map z) ≫ (ω K').hom = (ω K).hom ≫ n ◁ AE.map z)
    {L : UE} {x : UK} (l : L ⟶ G.obj x)
    (hl : ∀ K, Function.Bijective fun z : x ⟶ K => l ≫ G.map z) {pc n' : CE} (hc : pc = ME.obj L)
    (hn : n = n') (Y : CE) :
    Function.Bijective fun z : AE.obj x ⟶ Y =>
      (eqToHom hc ≫ ME.map l ≫ (ω x).hom ≫ eqToHom hn ▷ _) ≫ n' ◁ z := by
  subst hc hn
  let K := AE.objPreimage Y
  let i : AE.obj K ≅ Y := AE.objObjPreimageIso Y
  let ff := Functor.FullyFaithful.ofFullyFaithful AE
  let fe := Functor.FullyFaithful.ofFullyFaithful ME
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    ((whiskerLeftIso n i).homToEquiv.bijective.comp ((ω K).homToEquiv.bijective.comp
      (fe.homEquiv.bijective.comp ((hl K).comp
        (ff.homEquiv.symm.bijective.comp i.symm.homToEquiv.bijective)))))
  simp only [Function.comp_apply, Iso.homToEquiv_apply, Iso.symm_hom, whiskerLeftIso_hom]
  change (ME.map (l ≫ G.map (ff.preimage (z ≫ i.inv))) ≫ (ω K).hom) ≫ n ◁ i.hom = _
  rw [ME.map_comp, Category.assoc (ME.map l), hω, Functor.FullyFaithful.map_preimage]
  simp [← MonoidalCategory.whiskerLeft_comp]

/-- A composite with an identity, followed by another identity. -/
private theorem map_comp_eqToHom_middle {N : Type u₁} [Category.{v₁} N] {M : Type u₂}
    [Category.{v₂} M] (F : N ⥤ M) {X Y Y' : N} {W Z U : M} (l : X ⟶ Y) (h : Y = Y')
    (a : F.obj Y' = W) (i : W ≅ Z) (r : Z ⟶ U) (c : F.obj Y = W) :
    F.map (l ≫ eqToHom h) ≫ (eqToIso a ≪≫ i).hom ≫ r = F.map l ≫ (eqToHom c ≫ i.hom) ≫ r := by
  subst h a
  simp

end Kernel

/-- The image of an identity edge is an identity. -/
private theorem map_homMk_map_id {X Y : SSet.{u}} {M : Type u₁} [Category.{v₁} M]
    (F : ((truncation 2).obj Y).HomotopyCategory ⥤ M) (f : X ⟶ Y) (v : X _⦋0⦌) :
    F.map (HomotopyCategory.homMk ((Edge.id v).map f).toTruncated) = 𝟙 _ := by
  rw [Edge.map_id]
  exact (congrArg F.map (HomotopyCategory.homMk_id _)).trans (F.map_id _)

namespace transformFamily

open Operators SymmetricMonoidalInfinityCategory leftModuleOfFunctor

section Square

variable {B C E : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {f : A ⟶ associativeMonoidalTotal B.proj} {g : A ⟶ associativeMonoidalTotal C.proj}
  {gE : A ⟶ associativeMonoidalTotal E.proj}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj} {bf : B.total ⟶ E.total}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj} {cf : C.total ⟶ E.total}

/-- The images of the entries in `B` and in `C` agree in `E`. -/
theorem entryColours_square (hbf : IsSymmetricMonoidalFunctor B E bf)
    (hcf : IsSymmetricMonoidalFunctor C E cf)
    (hBq : hB ≫ associativeMonoidal E.proj = associativeMonoidal B.proj)
    (hCq : hC ≫ associativeMonoidal E.proj = associativeMonoidal C.proj)
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hf : f ≫ associativeMonoidal B.proj = p) (hg : g ≫ associativeMonoidal C.proj = p)
    (hgE : gE ≫ associativeMonoidal E.proj = p) (hfB : f ≫ hB = gE) (hgC : g ≫ hC = gE) :
    entryColours hg ⋙ colourMap hcf = entryColours hf ⋙ colourMap hbf :=
  (entryColours_comp_colourFunctor hcf hCq hCc hg hgE hgC).trans
    (entryColours_comp_colourFunctor hbf hBq hBb hf hgE hfB).symm

end Square

variable {𝒜 B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal B.proj}
  {g : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal C.proj}
  {gE : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal E.proj}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj} {bf : B.total ⟶ E.total}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj} {cf : C.total ⟶ E.total}

/-- The counit of `φ ⊣ R` in the fibre over `[0]`, naturally. -/
private theorem exists_counit {φ : leftModuleOfFunctor (associativeMonoidal C.proj) g ⟶
    leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    {R : leftModuleOfFunctor (associativeMonoidal E.proj) gE ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    (hgE : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal E.proj) gE)
    (hφ : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal C.proj) g)
      (toAlgebra (associativeMonoidal E.proj) gE) φ)
    (hR : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal E.proj) gE)
      (toAlgebra (associativeMonoidal C.proj) g) R)
    {κ : leftModuleOfFunctor (associativeMonoidal E.proj) gE ⊗ Δ[1] ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    (κ₀ : ι₀ ≫ κ = R ≫ φ) (κ₁ : ι₁ ≫ κ = 𝟙 _)
    (hκ : κ ≫ toAlgebra (associativeMonoidal E.proj) gE = fst _ _ ≫ toAlgebra
      (associativeMonoidal E.proj) gE) :
    ∃ kk : ∀ t : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal E.proj) gE) : SSet.{u}) _⦋0⦌,
        Edge (hφ.underlying.app _ (hR.underlying.app _ t)) t,
      (∀ t, (kk t).edge.1 = (MapEdge.component κ κ₀ κ₁ t.1).edge) ∧
      ∀ {t t'} (m : HomotopyCategory.mk
          (V := (truncation 2).obj (tensoredUnderlying (associativeMonoidal 𝒜.proj)
            (toAlgebra (associativeMonoidal E.proj) gE) : SSet.{u})) t ⟶
          HomotopyCategory.mk t'),
        (mapHomotopyCategory ((truncation 2).map hφ.underlying)).map
            ((mapHomotopyCategory ((truncation 2).map hR.underlying)).map m) ≫
            HomotopyCategory.homMk (kk t').toTruncated =
          HomotopyCategory.homMk (kk t).toTruncated ≫ m := by
  have hpc := (isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal)
    𝒜.proj).isCoCartesianFibration
  have := (hgE.isCoCartesianFibration_module hpc (isDeltaMonoidal_associativeMonoidal
    (hq := E.isSymmetricMonoidal) E.proj).isCoCartesianFibration).1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (fibre (toAlgebra (associativeMonoidal E.proj) gE ≫
    (associativeMonoidal 𝒜.proj)) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hκp : κ ≫ toAlgebra (associativeMonoidal E.proj) gE ≫ (associativeMonoidal 𝒜.proj) = fst _ _
    ≫ toAlgebra (associativeMonoidal E.proj) gE ≫ (associativeMonoidal 𝒜.proj) := by
    rw [reassoc_of% hκ]
  have hκP : (R ≫ φ) ≫ toAlgebra (associativeMonoidal E.proj) gE ≫ (associativeMonoidal 𝒜.proj) =
    toAlgebra (associativeMonoidal E.proj) gE ≫ (associativeMonoidal 𝒜.proj) :=
      (hR.comp hφ).comp_base
  choose kk hkk using fun t => exists_componentEdge (s := NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
    hκP (Category.id_comp _) κ₀ κ₁ hκp t
  refine ⟨kk, hkk, fun {t t'} m => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  refine Eq.trans ?_ ((componentEdge_natural hκP (Category.id_comp _) κ₀ κ₁ hκp e (kk t) (hkk t)
    (kk t') (hkk t')).trans ?_)
  · rfl
  · exact congrArg (HomotopyCategory.homMk (kk t).toTruncated ≫ ·)
      (congrArg (fun z : Edge _ _ => HomotopyCategory.homMk z.toTruncated)
        (Edge.ext (e := e.map (fibreMap (𝟙 _) (Category.id_comp _) _)) (e' := e) rfl))

/-- The transposes at the two faces commute with the actions. -/
private theorem actionIso_transpose
    {φ : leftModuleOfFunctor (associativeMonoidal C.proj) g ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    {R : leftModuleOfFunctor (associativeMonoidal E.proj) gE ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    {G : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    {H : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    (hpc : IsCoCartesianFibration (associativeMonoidal 𝒜.proj))
    (hgE : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal E.proj) gE)
    (hφ : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal C.proj) g)
      (toAlgebra (associativeMonoidal E.proj) gE) φ)
    (hR : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal E.proj) gE)
      (toAlgebra (associativeMonoidal C.proj) g) R)
    (hG : IsLinearFunctor (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) (toAlgebra (associativeMonoidal E.proj) gE) G)
    (hH : IsLinearFunctor (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) (toAlgebra (associativeMonoidal C.proj) g) H)
    {κ : leftModuleOfFunctor (associativeMonoidal E.proj) gE ⊗ Δ[1] ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    (κ₀ : ι₀ ≫ κ = R ≫ φ) (κ₁ : ι₁ ≫ κ = 𝟙 _)
    (hκ : κ ≫ toAlgebra (associativeMonoidal E.proj) gE = fst _ _ ≫ toAlgebra
      (associativeMonoidal E.proj) gE)
    {N : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⊗ Δ[1] ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    (N₀ : ι₀ ≫ N = H) (N₁ : ι₁ ≫ N = G ≫ R)
    (hN : N ≫ toAlgebra (associativeMonoidal C.proj) g = fst _ _ ≫
        (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)))
    {y : (fibre ((toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) ≫ (associativeMonoidal 𝒜.proj))
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal
      𝒜.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌} (FP : FacePair ((toAlgebra (associativeMonoidal 𝒜.proj)
        (𝟙 _)) ≫ (associativeMonoidal 𝒜.proj)) y v₀ v₁)
    (kk : ∀ t : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal E.proj) gE) : SSet.{u}) _⦋0⦌,
      Edge (hφ.underlying.app _ (hR.underlying.app _ t)) t)
    (hkk : ∀ t, (kk t).edge.1 = (MapEdge.component κ κ₀ κ₁ t.1).edge)
    (a₀ : Edge (hH.underlying.app _ v₀) (hR.underlying.app _ (hG.underlying.app _ v₀)))
    (ha₀ : a₀.edge.1 = (MapEdge.component N N₀ N₁ v₀.1).edge)
    (a₁ : Edge (hH.underlying.app _ v₁) (hR.underlying.app _ (hG.underlying.app _ v₁)))
    (ha₁ : a₁.edge.1 = (MapEdge.component N N₀ N₁ v₁.1).edge) :
    ∃ h, (markedColours hgE.1).map
          ((mapHomotopyCategory ((truncation 2).map hφ.underlying)).map
              (HomotopyCategory.homMk a₁.toTruncated) ≫
            HomotopyCategory.homMk (kk (hG.underlying.app _ v₁)).toTruncated) ≫
        (actionIso hgE hpc (FP.map G hG.comp_base hG.2)).hom =
      (actionIso hgE hpc ((FP.map H hH.comp_base hH.2).map φ hφ.comp_base hφ.2)).hom ≫
        ((eqToHom h : (entryColours hgE.1).obj (HomotopyCategory.mk (entry.app _
            ((fibreMap φ hφ.comp_base _).app _ ((fibreMap H hH.comp_base _).app _ y)))) ⟶
          (entryColours hgE.1).obj (HomotopyCategory.mk (entry.app _
            ((fibreMap G hG.comp_base _).app _ y)))) ⊗ₘ
          (markedColours hgE.1).map
            ((mapHomotopyCategory ((truncation 2).map hφ.underlying)).map
                (HomotopyCategory.homMk a₀.toTruncated) ≫
              HomotopyCategory.homMk (kk (hG.underlying.app _ v₀)).toTruncated)) := by
  have := quasicategory_nDelta_one.{u}
  have := ((IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).isCoCartesianFibration_module hpc
    hpc).1
  have : Quasicategory (leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _)) :=
    quasicategory_of_innerFibration
      ((toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) ≫ (associativeMonoidal 𝒜.proj))
  have hP := hH.comp hφ
  have hM := (hG.comp hR).comp hφ
  obtain ⟨h, e⟩ := actionIso_transformation hpc hgE hP.comp_base hM.comp_base hP.2 hM.2
    (θ := N ≫ φ) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) N₀))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) N₁))
    (by rw [Category.assoc, hφ.1, hN]) FP
    (a₀.map hφ.underlying) (congrArg (fun z => φ.app _ z) ha₀)
    (a₁.map hφ.underlying) (congrArg (fun z => φ.app _ z) ha₁)
  have hcomp : ∀ (v : (leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _)) _⦋0⦌)
      (t : (leftModuleOfFunctor (associativeMonoidal E.proj) gE) _⦋0⦌), G.app _ v = t →
      (MapEdge.component κ κ₀ κ₁ t).edge =
        SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ G ▷ Δ[1] ≫ κ) := fun v t hvt => by
    subst hvt
    exact (HoCat.component_whiskerRight κ _ v).symm
  obtain ⟨h', e'⟩ := actionIso_transformation hpc hgE hM.comp_base hG.comp_base hM.2 hG.2
    (θ := G ▷ Δ[1] ≫ κ) (by rw [ι₀_comp_assoc, κ₀, Category.assoc])
    (by rw [ι₁_comp_assoc, κ₁, Category.comp_id])
    (by rw [Category.assoc, hκ, whiskerRight_fst_assoc, hG.1]) FP
    (kk (hG.underlying.app _ v₀)) ((hkk _).trans (hcomp v₀.1 _ rfl))
    (kk (hG.underlying.app _ v₁)) ((hkk _).trans (hcomp v₁.1 _ rfl))
  exact ⟨_, (congrArg (· ≫ _) ((markedColours hgE.1).map_comp _ _)).trans ((comp_squares e e').trans
    (congrArg (fun z => _ ≫ (_ ⊗ₘ z)) ((markedColours hgE.1).map_comp _ _).symm))⟩

/-- A map universal in the kernel at an object, in colours. -/
private theorem bijective_kernel
    {ψ : leftModuleOfFunctor (associativeMonoidal B.proj) f ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    {T : Domain (associativeMonoidal B.proj) f E ⟶ leftModuleOfFunctor (associativeMonoidal E.proj)
      gE} (O : Operations (associativeMonoidal 𝒜.proj) ψ T)
    (hgE : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal E.proj) gE)
      (hψ : ψ ≫ toAlgebra (associativeMonoidal E.proj) gE = toAlgebra (associativeMonoidal B.proj)
        f)
    (hT : T ≫ toAlgebra (associativeMonoidal E.proj) gE = fst _ _ ≫ toAlgebra
      (associativeMonoidal B.proj) f)
    {x : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌}
    {v : (tensoredUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal B.proj) f)
      : SSet.{u}) _⦋0⦌}
    {w : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal E.proj) gE) : SSet.{u}) _⦋0⦌} {L}
    (l : L ⟶ HomotopyCategory.mk (V := (truncation 2).obj
      (tensoredUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal E.proj) gE) :
        SSet.{u})) w)
    (hx : HomotopyCategory.mk w = (mapHomotopyCategory ((truncation 2).map
      (lift (SSet.const v) (𝟙 _) ≫ Operations.valueMap hT))).obj (HomotopyCategory.mk x))
    (hl : ∀ K : ((truncation 2).obj (deltaUnderlying 1 (associativeMonoidal E.proj) :
      SSet.{u})).HomotopyCategory,
      Function.Bijective fun z : HomotopyCategory.mk x ⟶ K =>
        (l ≫ eqToHom hx) ≫ (mapHomotopyCategory ((truncation 2).map
          (lift (SSet.const v) (𝟙 _) ≫ Operations.valueMap hT))).map z)
    (ωv : (markedColours hgE.1).obj (HomotopyCategory.mk w) ≅
      (markedColours hgE.1).obj
          (HomotopyCategory.mk ((fibreMap ψ (Operations.marked_comp hψ) _).app _ v)) ⊗
        (assocColours E).obj (HomotopyCategory.mk x))
    (hωv : ∃ h, ωv.hom = eqToHom h ≫ (O.valueIso hψ hT hgE v x).hom)
    {pc n' : Colours (isOperatorCategory_homotopyIndex E)}
    (hc : pc = (markedColours hgE.1).obj L)
    (hn : (markedColours hgE.1).obj
      (HomotopyCategory.mk ((fibreMap ψ (Operations.marked_comp hψ) _).app _ v)) = n')
    (Y : Colours (isOperatorCategory_homotopyIndex E)) :
    Function.Bijective fun z : (assocColours E).obj (HomotopyCategory.mk x) ⟶ Y =>
      (eqToHom hc ≫ (markedColours hgE.1).map l ≫ ωv.hom ≫ eqToHom hn ▷ _) ≫ n' ◁ z := by
  have := quasicategory_nDelta_one.{u}
  have := (isDeltaMonoidal_associativeMonoidal (hq := E.isSymmetricMonoidal)
    E.proj).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  let mE := markedColours hgE.1
  have : mE.IsEquivalence := isEquivalence_markedColours hgE
  have : (assocColours E).IsEquivalence := isEquivalence_assocColours E
  let G := mapHomotopyCategory ((truncation 2).map
    (lift (SSet.const v) (𝟙 (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})) ≫
      Operations.valueMap hT))
  let hv := fun K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌ =>
    congrArg (fun z => mE.obj (HomotopyCategory.mk z))
      ((congrArg (fun w => (Operations.valueMap hT).app _ w)
        (show (lift (SSet.const v) (𝟙 _)).app _ K =
          (show ((tensoredUnderlying (associativeMonoidal 𝒜.proj)
            (toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) ⊗
            (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})) _⦋0⦌ from (v, K)) from
          Prod.ext (const_app_vertex v K) rfl)).trans rfl :
        (lift (SSet.const v) (𝟙 _) ≫ Operations.valueMap hT).app _ K =
          Operations.valueAt hT v K)
  let ωG : ∀ K : ((truncation 2).obj (deltaUnderlying 1 (associativeMonoidal E.proj) :
    SSet.{u})).HomotopyCategory,
      mE.obj (G.obj K) ≅ Operations.markedColour hψ hgE v ⊗ (assocColours E).obj K := fun K =>
    eqToIso (hv K.as.as) ≪≫ O.valueIso hψ hT hgE v K.as.as
  have hωG : ∀ {K K'} (z : K ⟶ K'), mE.map (G.map z) ≫ (ωG K').hom =
      (ωG K).hom ≫ _ ◁ (assocColours E).map z := by
    intro K K' z
    obtain ⟨K, rfl⟩ := HomotopyCategory.mk_surjective K
    obtain ⟨K', rfl⟩ := HomotopyCategory.mk_surjective K'
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq z
    have hedge : (e.map (lift (SSet.const v) (𝟙 _) ≫ Operations.valueMap hT)).edge =
        ((Operations.zeroEdge (Edge.id v) e).map (Operations.valueMap hT)).edge :=
      congrArg ((Operations.valueMap hT).app _)
        (Prod.ext ((const_app_one v e.edge).trans rfl) rfl)
    obtain ⟨_, _, he⟩ := map_homMk_of_edge_eq mE _ _ hedge
    have hid := map_homMk_map_id mE (fibreMap ψ (Operations.marked_comp hψ) _) v
    have hn := O.valueIso_natural hψ hT hgE (Edge.id v) e
    refine (congrArg (fun m => m ≫ (ωG (HomotopyCategory.mk K')).hom) he).trans
      ((eqToHom_middle (k' := hv K')).trans ?_)
    refine (congrArg (_ ≫ ·) (hn.trans (congrArg (_ ≫ ·) ?_))).trans (Category.assoc _ _ _).symm
    exact (congrArg (· ⊗ₘ _) hid).trans (id_tensorHom _ _)
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    (bijective_whiskerLeft (AE := assocColours E) (G := G) (ME := mE)
      (n := Operations.markedColour hψ hgE v) ωG hωG _ hl hc hn Y)
  refine congrArg (· ≫ _) (congrArg (_ ≫ ·) ?_)
  obtain ⟨_, hωx⟩ := hωv
  rw [hωx]
  exact map_comp_eqToHom_middle mE l hx (hv x) (O.valueIso hψ hT hgE v x) _ _

/-- **The components of a transpose are invertible.** -/
theorem isIso_transpose_component
    {ψ : leftModuleOfFunctor (associativeMonoidal B.proj) f ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    {φ : leftModuleOfFunctor (associativeMonoidal C.proj) g ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    {R : leftModuleOfFunctor (associativeMonoidal E.proj) gE ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    {T : Domain (associativeMonoidal B.proj) f E ⟶ leftModuleOfFunctor (associativeMonoidal E.proj)
      gE}
    {F : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⟶
      leftModuleOfFunctor (associativeMonoidal B.proj) f}
    {H : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    (hf : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal B.proj) f)
    (hg : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal C.proj) g)
    (hgE : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal E.proj) gE)
    (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
    (hBq : hB ≫ (associativeMonoidal E.proj) = (associativeMonoidal B.proj))
      (hCq : hC ≫ (associativeMonoidal E.proj) = (associativeMonoidal C.proj))
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hfB : f ≫ hB = gE) (hgC : g ≫ hC = gE)
    (hψ : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal B.proj) f)
      (toAlgebra (associativeMonoidal E.proj) gE) ψ)
    (hψa : ψ ≫ arrow (associativeMonoidal E.proj) gE = arrow (associativeMonoidal B.proj) f ≫
      (ihom (Δ[1] : SSet.{u})).map hB)
    (hφ : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal C.proj) g)
      (toAlgebra (associativeMonoidal E.proj) gE) φ)
    (hφa : φ ≫ arrow (associativeMonoidal E.proj) gE = arrow (associativeMonoidal C.proj) g ≫
      (ihom (Δ[1] : SSet.{u})).map hC)
    (hR : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal E.proj) gE)
      (toAlgebra (associativeMonoidal C.proj) g) R)
    (O : Operations (associativeMonoidal 𝒜.proj) ψ T)
      (hT : T ≫ toAlgebra (associativeMonoidal E.proj) gE = fst _ _ ≫ toAlgebra
        (associativeMonoidal B.proj) f)
    {x : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌}
    (hTx : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal B.proj) f)
      (toAlgebra (associativeMonoidal E.proj) gE)
      (lift (𝟙 _) (SSet.const x) ≫ T))
    {κ : leftModuleOfFunctor (associativeMonoidal E.proj) gE ⊗ Δ[1] ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) gE}
    (κ₀ : ι₀ ≫ κ = R ≫ φ) (κ₁ : ι₁ ≫ κ = 𝟙 _)
    (hκ : κ ≫ toAlgebra (associativeMonoidal E.proj) gE = fst _ _ ≫ toAlgebra
      (associativeMonoidal E.proj) gE)
    (hκu : ∀ (t : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal E.proj) gE) : SSet.{u}) _⦋0⦌)
      (k : Edge (hφ.underlying.app _ (hR.underlying.app _ t)) t),
      k.edge.1 = (MapEdge.component κ κ₀ κ₁ t.1).edge → ∀ V, Function.Bijective
        fun z : V ⟶ HomotopyCategory.mk (V := (truncation 2).obj
          (tensoredUnderlying (associativeMonoidal 𝒜.proj)
            (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u})) (hR.underlying.app _ t) =>
          (mapHomotopyCategory ((truncation 2).map hφ.underlying)).map z ≫
            HomotopyCategory.homMk k.toTruncated)
    (hF : IsLinearFunctor (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) (toAlgebra (associativeMonoidal B.proj) f) F)
    (hH : IsLinearFunctor (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) (toAlgebra (associativeMonoidal C.proj) g) H)
    {N : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⊗ Δ[1] ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    (N₀ : ι₀ ≫ N = H) (N₁ : ι₁ ≫ N = F ≫ (lift (𝟙 _) (SSet.const x) ≫ T) ≫ R)
    (hN : N ≫ toAlgebra (associativeMonoidal C.proj) g = fst _ _ ≫
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)))
    {y : (fibre ((toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) ≫ (associativeMonoidal 𝒜.proj))
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal
      𝒜.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌} (FP : FacePair ((toAlgebra (associativeMonoidal 𝒜.proj)
        (𝟙 _)) ≫ (associativeMonoidal 𝒜.proj)) y v₀ v₁)
    (j : (markedColours (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1).obj
      (HomotopyCategory.mk v₀) ≅ 𝟙_ _)
    {b : (tensoredUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal B.proj) f)
      : SSet.{u}) _⦋0⦌}
    (ε : HomotopyCategory.mk (V := (truncation 2).obj
      (tensoredUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal B.proj) f) :
        SSet.{u})) (hF.underlying.app _ v₁) ⟶
        HomotopyCategory.mk b)
    (hε : ∀ V, Function.Bijective fun z : V ⟶ HomotopyCategory.mk v₁ =>
      (mapHomotopyCategory ((truncation 2).map hF.underlying)).map z ≫ ε)
    (a₀ : Edge (hH.underlying.app _ v₀)
      (hR.underlying.app _ (hTx.underlying.app _ (hF.underlying.app _ v₀))))
    (ha₀ : a₀.edge.1 = (MapEdge.component N N₀ N₁ v₀.1).edge)
    (a₁ : Edge (hH.underlying.app _ v₁)
      (hR.underlying.app _ (hTx.underlying.app _ (hF.underlying.app _ v₁))))
    (ha₁ : a₁.edge.1 = (MapEdge.component N N₀ N₁ v₁.1).edge)
    (hx : HomotopyCategory.mk (hTx.underlying.app _ (hF.underlying.app _ v₀)) =
      (mapHomotopyCategory ((truncation 2).map
        (lift (SSet.const (hF.underlying.app _ v₀)) (𝟙 _) ≫ Operations.valueMap hT))).obj
          (HomotopyCategory.mk x))
    (hη : ∀ K : ((truncation 2).obj (deltaUnderlying 1 (associativeMonoidal E.proj) :
      SSet.{u})).HomotopyCategory,
      Function.Bijective fun z : HomotopyCategory.mk x ⟶ K =>
      HomotopyCategory.homMk a₀.toTruncated ≫
        (mapHomotopyCategory ((truncation 2).map hR.underlying)).map
          (eqToHom hx ≫ (mapHomotopyCategory ((truncation 2).map
            (lift (SSet.const (hF.underlying.app _ v₀)) (𝟙 _) ≫ Operations.valueMap hT))).map z))
    {n' : Colours (isOperatorCategory_homotopyIndex B)}
    [ExactPairing ((markedColours hf.1).obj (HomotopyCategory.mk (hF.underlying.app _ v₀))) n']
    {g'} (adjg : entryColours hf.1 ⊣ g') {p'} (adjp : colourMap hcf ⊣ p')
    [IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp
      (eqToHom (entryColours_square hbf hcf hBq hCq hBb hCc hf.1 hg.1 hgE.1 hfB hgC))
      ((markedColours hf.1).obj (HomotopyCategory.mk b) ⊗ n'))]
    [IsIso (adjp.projectionMapRight
      ((colourMap hbf).obj ((markedColours hf.1).obj (HomotopyCategory.mk b) ⊗ n'))
      ((markedColours hg.1).obj (HomotopyCategory.mk (hH.underlying.app _ v₀))))] :
    IsIso (HomotopyCategory.homMk a₁.toTruncated ≫
      (mapHomotopyCategory ((truncation 2).map hR.underlying)).map
        ((mapHomotopyCategory ((truncation 2).map hTx.underlying)).map ε)) := by
  have hp := isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal) 𝒜.proj
  have hpc := hp.isCoCartesianFibration
  have hEc := (isDeltaMonoidal_associativeMonoidal (hq := E.isSymmetricMonoidal)
    E.proj).isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := ((IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).isCoCartesianFibration_module hpc
    hpc).1
  have : Quasicategory (leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _)) :=
    quasicategory_of_innerFibration
      ((toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) ≫ (associativeMonoidal 𝒜.proj))
  have hBc := (isDeltaMonoidal_associativeMonoidal (hq := B.isSymmetricMonoidal)
    B.proj).isCoCartesianFibration
  have := (hf.isCoCartesianFibration_module hpc hBc).1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := (hgE.isCoCartesianFibration_module hpc hEc).1
  have : Quasicategory (fibre (toAlgebra (associativeMonoidal E.proj) gE ≫
    (associativeMonoidal 𝒜.proj)) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  let Φ₀ := mapHomotopyCategory ((truncation 2).map hφ.underlying)
  let R₀ := mapHomotopyCategory ((truncation 2).map hR.underlying)
  let T₀ := mapHomotopyCategory ((truncation 2).map hTx.underlying)
  let mB := markedColours hf.1
  let mC := markedColours hg.1
  let mE := markedColours hgE.1
  have : mB.IsEquivalence := isEquivalence_markedColours hf
  have : mC.IsEquivalence := isEquivalence_markedColours hg
  have : mE.IsEquivalence := isEquivalence_markedColours hgE
  have : (assocColours E).IsEquivalence := isEquivalence_assocColours E
  have hBm := markedColours_comp_colourMap hbf hBb hψ.1 hψa hf.1 hgE.1
  have hCm := markedColours_comp_colourMap hcf hCc hφ.1 hφa hg.1 hgE.1
  obtain ⟨ω, hω, hωv, hωf⟩ := O.exists_valueIsoAt hψ.1 hT hgE hpc hψ.2 x hTx
  obtain ⟨kk, hkk, hkt⟩ := exists_counit hgE hφ hR κ₀ κ₁ hκ
  let kt : ∀ t : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal E.proj) gE) : SSet.{u}) _⦋0⦌,
      Φ₀.obj (R₀.obj (HomotopyCategory.mk t)) ⟶ HomotopyCategory.mk t := fun t =>
    HomotopyCategory.homMk (kk t).toTruncated
  -- the transpose at the two faces
  let l₀ : Φ₀.obj (HomotopyCategory.mk (hH.underlying.app _ v₀)) ⟶
      HomotopyCategory.mk (hTx.underlying.app _ (hF.underlying.app _ v₀)) :=
    Φ₀.map (HomotopyCategory.homMk a₀.toTruncated) ≫ kt _
  let l₁ : Φ₀.obj (HomotopyCategory.mk (hH.underlying.app _ v₁)) ⟶
      HomotopyCategory.mk (hTx.underlying.app _ (hF.underlying.app _ v₁)) :=
    Φ₀.map (HomotopyCategory.homMk a₁.toTruncated) ≫ kt _
  let FB := FP.map F hF.comp_base hF.2
  let FH := FP.map H hH.comp_base hH.2
  obtain ⟨hHT, e₁⟩ := actionIso_transpose hpc hgE hφ hR (hF.comp hTx) hH κ₀ κ₁ hκ
    (N₁ := N₁.trans (Category.assoc _ _ _).symm) N₀ hN FP kk hkk a₀ ha₀ a₁ ha₁
  obtain ⟨hTψ, e₂⟩ := hωf FB hTx.comp_base
  obtain ⟨hEH, hc₀, hc₁, e₃⟩ := colourMap_actionIso hcf hCc hφ.1 hφa hpc hg hgE hφ.2 FH
  obtain ⟨hEψ, hn₀, hn₁, e₄⟩ := colourMap_actionIso hbf hBb hψ.1 hψa hpc hf hgE hψ.2 FB
  -- the data of the criterion
  let r : ((truncation 2).obj (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) :
    SSet.{u})).HomotopyCategory :=
    HomotopyCategory.mk (entry.app _ ((fibreMap F hF.comp_base _).app _ y))
  have hrH : (entryColours hg.1).obj (HomotopyCategory.mk
      (entry.app _ ((fibreMap H hH.comp_base _).app _ y))) = (entryColours hg.1).obj r :=
    congrArg (fun z => (entryColours hg.1).obj (HomotopyCategory.mk z)) (Subtype.ext
      ((congrArg (fun ζ : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⟶ _ => ζ.app _ y.1)
        hH.1).trans
        (congrArg (fun ζ : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⟶ _ => ζ.app _
          y.1) hF.1).symm))
  let aB := actionIso hf hpc FB
  let aC := actionIso hg hpc FH ≪≫ whiskerRightIso (eqToIso hrH) _
  let vb : mE.obj (HomotopyCategory.mk (hTx.underlying.app _ b)) ≅
      (colourMap hbf).obj (mB.obj (HomotopyCategory.mk b)) ⊗
        (assocColours E).obj (HomotopyCategory.mk x) :=
    ω b ≪≫ whiskerRightIso (eqToIso (Functor.congr_obj hBm (HomotopyCategory.mk b)).symm) _
  let tb := hTx.underlying.app _ b
  let κc := eqToHom (Functor.congr_obj hCm (R₀.obj (HomotopyCategory.mk tb))) ≫
    mE.map (kt tb) ≫ vb.hom
  let η : (colourMap hcf).obj (mC.obj (HomotopyCategory.mk (hH.underlying.app _ v₀))) ⟶
      (colourMap hbf).obj (mB.obj (HomotopyCategory.mk (hF.underlying.app _ v₀))) ⊗
        (assocColours E).obj (HomotopyCategory.mk x) :=
    eqToHom hc₀ ≫ mE.map l₀ ≫ (ω (hF.underlying.app _ v₀)).hom ≫ eqToHom hn₀.symm ▷ _
  let z₁ := HomotopyCategory.homMk a₁.toTruncated ≫ R₀.map (T₀.map ε)
  suffices h : IsIso (mC.map z₁) from isIso_of_reflects_iso z₁ mC
  refine CategoryTheory.Adjunction.isIso_transpose_of_unit_baseChange (n' := n') (r := r)
    (n := (markedColours hf.1).obj (HomotopyCategory.mk (hF.underlying.app _ v₀)))
    (c := (markedColours hg.1).obj (HomotopyCategory.mk (hH.underlying.app _ v₀))) adjg adjp
    (eqToHom (entryColours_square hbf hcf hBq hCq hBb hCc hf.1 hg.1 hgE.1 hfB hgC)) aB (mB.map ε)
    (fun V => bijective_freeCounit hf hF FP j ε hε V) η ?_ κc
    (bijective_of_equivalences hCm (hκu tb (kk tb) (hkk tb)) vb) aC
    (eqToHom hc₁ ≫ mE.map l₁ ≫ (ω (hF.underlying.app _ v₁)).hom ≫ eqToHom hn₁.symm ▷ _) ?_ _ ?_
  · -- universality in the kernel
    refine fun Y => bijective_kernel O hgE hψ.1 hT l₀ hx (fun K => ?_) _ (hωv _) hc₀ hn₀.symm Y
    obtain ⟨K, rfl⟩ := HomotopyCategory.mk_surjective K
    let t' := (lift (SSet.const (hF.underlying.app _ v₀)) (𝟙 _) ≫
      Operations.valueMap hT).app _ K
    refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      ((hκu t' (kk t') (hkk t') _).comp (hη _))
    exact (congrArg (· ≫ _) (Φ₀.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hkt _)).trans ((Category.assoc _ _ _).symm.trans
        (Category.assoc _ _ _).symm)))
  · -- the two actions
    have hpC := map_comp_δ (colourMap hcf) (actionIso hg hpc FH).hom hrH
      (c := (markedColours hg.1).obj (HomotopyCategory.mk (hH.underlying.app _ v₀)))
    refine Eq.trans (assemble (q₁ := hn₁.symm) (q₀ := hn₀.symm) (hr := congrArg (colourMap hcf).obj
      hrH)
      (he := Functor.congr_obj (entryColours_square hbf hcf hBq hCq hBb hCc hf.1 hg.1 hgE.1 hfB
        hgC) r) e₁ e₂ ((Category.assoc _ _ _).trans e₃) ((Category.assoc _ _ _).trans e₄)) ?_
    rw [eqToHom_app]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hpC.symm)).trans
      (Category.assoc _ _ _)
  · -- the value at the map to `b`
    refine (map_map_comp_eq hCm z₁ vb.hom).trans ?_
    have hz := map_comp_naturality (Φ := Φ₀) (R := R₀) (HomotopyCategory.homMk a₁.toTruncated)
      (hkt (T₀.map ε))
    refine (congrArg (fun z => _ ≫ z ≫ _) ((congrArg mE.map hz).trans (mE.map_comp _ _))).trans ?_
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq ε
    exact finish (h₁ := hn₁.symm) (hb := (Functor.congr_obj hBm (HomotopyCategory.mk b)).symm)
      (hω e)
      (map_eq_conj hBm (HomotopyCategory.homMk e.toTruncated))

end transformFamily

end InfinityCat
