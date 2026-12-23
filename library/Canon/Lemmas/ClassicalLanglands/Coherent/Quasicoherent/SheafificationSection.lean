import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.RingTheory.BaseChangeMapLocalization
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Sections of the sheaf associated with a presheaf of modules localizing on affine opens

If a presheaf of modules turns basic open subsets of affine opens into localizations, then it has
the same sections as its associated sheaf on affine opens, and the latter is quasi-coherent.

## Main results

* `Scheme.Modules.bijective_sheafificationSection`
* `Scheme.Modules.isQuasicoherent_sheafification`
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (P : X.PresheafOfModules)

/-- Sections of a presheaf of modules as a module over the functions. -/
local instance (U : X.Opens) : Module Γ(X, U) (P.presheaf.obj (op U)) := (P.obj (op U)).isModule

/-- The sheaf associated with a presheaf of modules. -/
abbrev sheafificationModules : X.Modules :=
  (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P

/-- The canonical map from the sections of a presheaf to those of its associated sheaf. -/
def sheafificationSection (U : X.Opens) :
    P.presheaf.obj (op U) →+ Γ(sheafificationModules P, U) :=
  ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf).app (op U)).hom

lemma sheafificationSection_smul (U : X.Opens) (r : Γ(X, U)) (x : P.presheaf.obj (op U)) :
    sheafificationSection P U (r • x) = r • sheafificationSection P U x :=
  (((_root_.PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).unit.app P).app (op U)).hom.map_smul r x

lemma res_sheafificationSection {U V : X.Opens} (h : V ≤ U) (x : P.presheaf.obj (op U)) :
    (sheafificationModules P).res h (sheafificationSection P U x) =
      sheafificationSection P V (P.presheaf.map (homOfLE h).op x) :=
  (NatTrans.naturality_apply
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) (homOfLE h).op x).symm

/-- Restriction to basic opens of affine opens is localization. -/
abbrev IsLocalizingPresheaf : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U → ∀ f : Γ(X, U),
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.IsBaseChangeMap
      (P.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom

variable {P}

lemma exists_torsion_of_isBaseChangeMap {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U))
    (h : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.IsBaseChangeMap
      (P.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) (x : P.presheaf.obj (op U))
    (hx : P.presheaf.map (homOfLE (X.basicOpen_le f)).op x = 0) : ∃ n : ℕ, f ^ n • x = 0 :=
  ((RingHom.isBaseChangeMap_iff_of_away f (hU.isLocalization_basicOpen f) h.map_smul).mp h).2 x hx

lemma exists_lift_of_isBaseChangeMap {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U))
    (h : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.IsBaseChangeMap
      (P.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom)
    (y : P.presheaf.obj (op (X.basicOpen f))) :
    ∃ (n : ℕ) (x : P.presheaf.obj (op U)), P.presheaf.map (homOfLE (X.basicOpen_le f)).op x =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • y :=
  ((RingHom.isBaseChangeMap_iff_of_away f (hU.isLocalization_basicOpen f) h.map_smul).mp h).1 y

variable (hP : IsLocalizingPresheaf P)
include hP

/-- Sections over an affine open are not changed by sheafification: injectivity. -/
lemma injective_sheafificationSection {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (sheafificationSection P U) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  let I : Ideal Γ(X, U) := (⊥ : Submodule Γ(X, U) (P.presheaf.obj (op U))).comap
    (LinearMap.toSpanSingleton Γ(X, U) _ x)
  suffices I = ⊤ by simpa [I] using (Ideal.eq_top_iff_one _).mp this
  have hmem := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) x 0
    (hx.trans (map_zero _).symm)
  rw [← Ideal.span_eq I, ← hU.self_le_iSup_basicOpen_iff]
  intro z hz
  obtain ⟨V, i, hi, hzV⟩ := hmem z hz
  obtain ⟨f, hfV, hzf⟩ := hU.exists_basicOpen_le ⟨z, hzV⟩ hz
  obtain ⟨n, hn⟩ := exists_torsion_of_isBaseChangeMap hU f (hP U hU f) x <| by
    change P.presheaf.map i.op x = P.presheaf.map i.op 0 at hi
    rw [show (homOfLE (X.basicOpen_le f)).op = i.op ≫ (homOfLE hfV).op from Subsingleton.elim _ _,
      Functor.map_comp, ConcreteCategory.comp_apply, hi, map_zero, map_zero]
  exact Opens.mem_iSup.mpr ⟨⟨f ^ (n + 1), by simp [I, pow_succ', mul_smul, hn]⟩,
    by rwa [X.basicOpen_pow _ (Nat.succ_pos n)]⟩

/-- Sections over an affine open are not changed by sheafification. -/
theorem bijective_sheafificationSection {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (sheafificationSection P U) := by
  refine ⟨injective_sheafificationSection hP hU, fun t ↦ ?_⟩
  let M := sheafificationModules P
  let ρ : P.presheaf.obj (op U) →ₗ[Γ(X, U)] Γ(M, U) :=
    { sheafificationSection P U with map_smul' := sheafificationSection_smul P U }
  let J : Ideal Γ(X, U) := ρ.range.comap (LinearMap.toSpanSingleton Γ(X, U) _ t)
  suffices J = ⊤ by
    obtain ⟨a, ha⟩ := (Ideal.eq_top_iff_one _).mp this
    exact ⟨a, ha.trans (one_smul _ t)⟩
  have hmem := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) (U := op U) t
  -- near every point some basic open has a section with image `t`
  have hloc (z : X) (hz : z ∈ U) : ∃ (g : Γ(X, U)) (s : P.presheaf.obj (op (X.basicOpen g))),
      z ∈ X.basicOpen g ∧
        sheafificationSection P _ s = M.res (X.basicOpen_le g) t := by
    obtain ⟨V, i, ⟨s, hs⟩, hzV⟩ := hmem z hz
    obtain ⟨g, hgV, hzg⟩ := hU.exists_basicOpen_le ⟨z, hzV⟩ hz
    refine ⟨g, P.presheaf.map (homOfLE hgV).op s, hzg, ?_⟩
    rw [← res_sheafificationSection, show sheafificationSection P V s = M.res i.le t from hs,
      res_res]
  choose g s hg hs using hloc
  obtain ⟨T, hT⟩ := hU.isCompact.elim_finite_subcover (fun z : U ↦ (X.basicOpen (g z.1 z.2) : Set X))
    (fun z ↦ (X.basicOpen _).2) (fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩, hg z hz⟩)
  rw [← Ideal.span_eq J, ← hU.self_le_iSup_basicOpen_iff]
  intro z hz
  obtain ⟨n, x, hx⟩ := exists_lift_of_isBaseChangeMap hU (g z hz) (hP U hU _) (s z hz)
  -- `g ^ n • t` and the image of `x` agree up to a power of `g` on each member of the cover
  have key (w : T) : ∃ m : ℕ, M.res (X.basicOpen_le (g w.1.1 w.1.2))
      ((g z hz) ^ m • ((g z hz) ^ n • t - ρ x)) = 0 := by
    let W := X.basicOpen (g w.1.1 w.1.2)
    let e := X.presheaf.map (homOfLE (X.basicOpen_le (g w.1.1 w.1.2))).op (g z hz)
    let y : P.presheaf.obj (op W) := e ^ n • s w.1.1 w.1.2 -
      P.presheaf.map (homOfLE (X.basicOpen_le _)).op x
    have hy : sheafificationSection P W y =
        M.res (X.basicOpen_le _) ((g z hz) ^ n • t - ρ x) := by
      rw [map_sub, sheafificationSection_smul, hs, ← res_sheafificationSection]
      change _ = M.presheaf.map _ ((g z hz) ^ n • t - ρ x)
      rw [map_sub]
      change _ = M.res _ (_ • _) - _
      rw [res_smul, map_pow]
      rfl
    have he : X.basicOpen e ≤ X.basicOpen (g z hz) :=
      (basicOpen_restrict _ _).trans_le inf_le_right
    have hWaff : IsAffineOpen W := hU.basicOpen _
    obtain ⟨m, hm⟩ := exists_torsion_of_isBaseChangeMap hWaff e (hP W hWaff e) y <| by
      apply injective_sheafificationSection hP (hWaff.basicOpen e)
      rw [map_zero, ← res_sheafificationSection, hy, res_res,
        ← res_res (X.basicOpen_le (g z hz)) he]
      have h₁ : M.res (X.basicOpen_le (g z hz)) ((g z hz) ^ n • t - ρ x) = 0 := by
        change M.presheaf.map _ _ = 0
        rw [map_sub, sub_eq_zero]
        change M.res _ (_ • _) = M.res _ (sheafificationSection P U x)
        rw [res_smul, ← hs z hz, res_sheafificationSection, hx, sheafificationSection_smul,
          map_pow]
      rw [h₁]
      exact map_zero _
    refine ⟨m, ?_⟩
    rw [res_smul, map_pow, ← hy]
    exact (sheafificationSection_smul P W _ y).symm.trans (congr($(congrArg _ hm)).trans (map_zero _))
  choose m hm using key
  refine Opens.mem_iSup.mpr ⟨⟨(g z hz) ^ ((⨆ w, m w) + n + 1), ?_⟩,
    by rw [X.basicOpen_pow _ (Nat.succ_pos _)]; exact hg z hz⟩
  suffices h : g z hz ^ (⨆ w, m w) • (g z hz ^ n • t - ρ x) = 0 by
    rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at h
    rw [pow_succ]
    exact J.mul_mem_right _ ⟨g z hz ^ (⨆ w, m w) • x, (ρ.map_smul _ _).trans h.symm⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩
    (fun w : T ↦ X.basicOpen (g w.1.1 w.1.2)) U (fun w ↦ homOfLE (X.basicOpen_le _))
    (fun y hy ↦ ?_) _ _ fun w ↦ ?_
  · obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp (hT hy)
    exact Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hyw⟩
  · change M.res _ _ = M.res _ 0
    have hmw : m w ≤ ⨆ w, m w := le_ciSup (Finite.bddAbove_range _) _
    rw [← Nat.sub_add_cancel hmw, pow_add, mul_smul, res_smul, hm w]
    simp [res]

/-- The sheaf associated with a presheaf localizing on affine opens localizes there. -/
theorem isLocalizingOn_sheafification {U : X.Opens} (hU : IsAffineOpen U) :
    (sheafificationModules P).IsLocalizingOn U := by
  refine ⟨fun f y ↦ ?_, fun f t ht ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (bijective_sheafificationSection hP (hU.basicOpen f)).2 y
    obtain ⟨n, x, hx⟩ := exists_lift_of_isBaseChangeMap hU f (hP U hU f) y
    exact ⟨n, sheafificationSection P U x,
      (res_sheafificationSection P _ x).trans
        ((congrArg _ hx).trans (sheafificationSection_smul P _ _ y))⟩
  · obtain ⟨x, rfl⟩ := (bijective_sheafificationSection hP hU).2 t
    rw [res_sheafificationSection] at ht
    obtain ⟨n, hn⟩ := exists_torsion_of_isBaseChangeMap hU f (hP U hU f) x
      ((bijective_sheafificationSection hP (hU.basicOpen f)).1 (ht.trans (map_zero _).symm))
    exact ⟨n, (sheafificationSection_smul P U _ x).symm.trans
      ((congrArg _ hn).trans (map_zero _))⟩

/-- The sheaf associated with a presheaf localizing on affine opens is quasi-coherent. -/
theorem isQuasicoherent_sheafification : (sheafificationModules P).IsQuasicoherent :=
  (isQuasicoherent_iff_forall_isLocalizingOn _).2 fun _ hU ↦ isLocalizingOn_sheafification hP hU

end AlgebraicGeometry.Scheme.Modules
