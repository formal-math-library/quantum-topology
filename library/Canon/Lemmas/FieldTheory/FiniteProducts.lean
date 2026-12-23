/-
Prefactorization algebras by the products of all finite families.
-/
import Canon.FieldTheory.Prefactorization

/-!
# Prefactorization algebras and products of finite families

A prefactorization algebra has a product for every finite family of pairwise disjoint opens inside
a larger one.  The structure `PrefactorizationAlgebra` keeps the products of two opens and of none.
Here the products of all finite families are the data, with the laws of the source, and it is
proved that the two are the same.

## Main definitions

* `PrefactorizationAlgebra.FiniteProducts A`: products of all finite families on the complexes `A`.
* `PrefactorizationAlgebra.FiniteProducts.toAlgebra`: the prefactorization algebra of its products
  of at most two factors.

## Main results

* `PrefactorizationAlgebra.existsUnique_finiteProducts`: every prefactorization algebra comes from
  exactly one system of finite products.
* `PrefactorizationAlgebra.finiteProducts_prod`: these are the products `prod` of the algebra.
-/

universe v u w

open CategoryTheory TopologicalSpace

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]

/-- A homogeneous element of the complex of an open subset. -/
structure Element (A : Opens X → CochainComplex (ModuleCat.{v} R) ℤ) where
  /-- The open subset. -/
  support : Opens X
  /-- The degree. -/
  deg : ℤ
  /-- The element. -/
  val : (A support).X deg

variable {A : Opens X → CochainComplex (ModuleCat.{v} R) ℤ}

/-- The differential of an element. -/
def Element.d (a : Element A) : Element A :=
  ⟨a.support, a.deg + 1, (A a.support).d a.deg (a.deg + 1) a.val⟩

/-- The elements of the list lie over pairwise disjoint opens inside `W`, and their degrees have
the sum `r`. -/
structure IsFamily (L : List (Element A)) (W : Opens X) (r : ℤ) : Prop where
  pairwise : L.Pairwise fun a b => Disjoint a.support b.support
  le : ∀ a ∈ L, a.support ≤ W
  sum_deg : (L.map Element.deg).sum = r

variable {L L' : List (Element A)} {a b : Element A} {U V W : Opens X} {p q r : ℤ}

theorem IsFamily.swap (h : IsFamily (L ++ a :: b :: L') W r) :
    IsFamily (L ++ b :: a :: L') W r := by
  have e : (L ++ a :: b :: L').Perm (L ++ b :: a :: L') := (List.Perm.swap b a L').append_left L
  exact ⟨(e.pairwise_iff fun h => h.symm).1 h.pairwise, fun x hx => h.le x (e.mem_iff.2 hx),
    (e.map _).sum_eq.symm.trans h.sum_deg⟩

theorem IsFamily.of_support_eq (h : IsFamily L W r)
    (e : L'.map Element.support = L.map Element.support) (hq : (L'.map Element.deg).sum = q) :
    IsFamily L' W q := by
  refine ⟨?_, fun a ha => ?_, hq⟩
  · have := h.pairwise
    rw [← List.pairwise_map (f := Element.support) (R := Disjoint)] at this ⊢
    rwa [e]
  · have : a.support ∈ L.map Element.support := e ▸ List.mem_map_of_mem ha
    obtain ⟨b, hb, e⟩ := List.mem_map.1 this
    exact e ▸ h.le b hb

theorem IsFamily.modify (h : IsFamily L W r) (i : Fin L.length) :
    IsFamily (L.modify i Element.d) W (r + 1) := by
  obtain ⟨i, hi⟩ := i
  have hL : (L.modify i Element.d).map Element.support = L.map Element.support ∧
      ((L.modify i Element.d).map Element.deg).sum = (L.map Element.deg).sum + 1 := by
    clear h
    induction L generalizing i with
    | nil => simp at hi
    | cons a L ih =>
      cases i with
      | zero => exact ⟨rfl, by simp [Element.d]; ring⟩
      | succ i =>
        obtain ⟨h1, h2⟩ := ih i (by simpa using hi)
        exact ⟨by simp [h1], by simp [h2]; ring⟩
  exact h.of_support_eq hL.1 (hL.2.trans (by rw [h.sum_deg]))

/-- A finite family of elements over disjoint opens, ready to be multiplied in `support`. -/
structure Family (A : Opens X → CochainComplex (ModuleCat.{v} R) ℤ) where
  /-- The elements. -/
  list : List (Element A)
  /-- The open in which they are multiplied. -/
  support : Opens X
  /-- The degree of the product. -/
  deg : ℤ
  isFamily : IsFamily list support deg

theorem IsFamily.flatten {M : List (Family A)} {f : ∀ m : Family A, (A m.support).X m.deg}
    (h : IsFamily (M.map fun m => ⟨m.support, m.deg, f m⟩) W r) :
    IsFamily (M.map Family.list).flatten W r := by
  refine ⟨List.pairwise_flatten.2 ⟨?_, ?_⟩, fun a ha => ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨m, -, rfl⟩
    exact m.isFamily.pairwise
  · have := h.pairwise
    rw [List.pairwise_map] at this ⊢
    exact this.imp fun {m m'} hd x hx y hy =>
      hd.mono (m.isFamily.le x hx) (m'.isFamily.le y hy)
  · obtain ⟨_, hl, ha⟩ := List.mem_flatten.1 ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact (m.isFamily.le a ha).trans (h.le _ (List.mem_map_of_mem hm))
  · rw [← h.sum_deg, List.map_flatten, List.sum_flatten, List.map_map, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun m _ => m.isFamily.sum_deg)

variable (A)

/-- **The products of all finite families**, the data of a prefactorization algebra as Costello and
Gwilliam define it (p. 1 of their survey), for complexes in place of vector spaces: for every finite
family of elements over pairwise disjoint opens inside `W` a product over `W`,

* linear in every factor, and a chain map on the tensor product of the complexes;
* symmetric, with the sign of Koszul;
* compatible: the products of families inside disjoint opens have as their product that of all the
  elements, and an element alone is its own product. -/
structure FiniteProducts where
  /-- The product of a family. -/
  prod {L : List (Element A)} {W : Opens X} {r : ℤ} (h : IsFamily L W r) : (A W).X r
  exists_linearMap (L L' : List (Element A)) (U W : Opens X) (p r : ℤ) :
    ∃ f : (A U).X p →ₗ[R] (A W).X r,
      ∀ a (h : IsFamily (L ++ ⟨U, p, a⟩ :: L') W r), prod h = f a
  d_prod {L : List (Element A)} {W : Opens X} {r : ℤ} (h : IsFamily L W r) :
    (A W).d r (r + 1) (prod h) =
      ∑ i : Fin L.length, ((L.take i).map Element.deg).sum.negOnePow • prod (h.modify i)
  prod_swap {L L' : List (Element A)} {a b : Element A} {W : Opens X} {r : ℤ}
    (h : IsFamily (L ++ a :: b :: L') W r) :
    prod h = (a.deg * b.deg).negOnePow • prod h.swap
  prod_prod {M : List (Family A)} {W : Opens X} {r : ℤ}
    (h : IsFamily (M.map fun m => ⟨m.support, m.deg, prod m.isFamily⟩) W r) :
    prod h = prod h.flatten
  prod_single (a : Element A) (h : IsFamily [a] a.support a.deg) : prod h = a.val

variable {A}

theorem isFamily_nil : IsFamily ([] : List (Element A)) W 0 :=
  ⟨List.Pairwise.nil, by simp, rfl⟩

theorem isFamily_single (h : U ≤ W) (a : (A U).X p) : IsFamily [⟨U, p, a⟩] W p :=
  ⟨List.pairwise_singleton _ _, by simpa using h, by simp⟩

theorem isFamily_pair (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) (hr : p + q = r)
    (a : (A U).X p) (b : (A V).X q) : IsFamily [⟨U, p, a⟩, ⟨V, q, b⟩] W r :=
  ⟨by simpa using h, by simpa using ⟨hU, hV⟩, by simpa using hr⟩

namespace FiniteProducts

variable (P : FiniteProducts A)

/-- A product as a linear map in one of its factors. -/
theorem isLinearMap (L L' : List (Element A))
    (h : ∀ a : (A U).X p, IsFamily (L ++ ⟨U, p, a⟩ :: L') W r) :
    IsLinearMap R fun a => P.prod (h a) := by
  obtain ⟨f, hf⟩ := P.exists_linearMap L L' U W p r
  exact ⟨fun a b => by rw [hf, hf, hf, map_add], fun c a => by rw [hf, hf, map_smul]⟩

/-- The prefactorization algebra of the products of at most two factors. -/
def toAlgebra : PrefactorizationAlgebra.{v} R X where
  obj := A
  extend {U W} h :=
    { f := fun p => ModuleCat.ofHom (P.isLinearMap [] [] fun a => isFamily_single h a).mk'
      comm' := by
        rintro p _ rfl
        ext a
        refine (P.d_prod (isFamily_single h a)).trans ((Fin.sum_univ_one _).trans ?_)
        exact (congrArg (· • _) Int.negOnePow_zero).trans (one_smul _ _) }
  extend_refl U := by
    ext p a
    exact P.prod_single ⟨U, p, a⟩ _
  extend_trans {U V W} h h' := by
    ext p a
    exact P.prod_prod (M := [⟨_, V, p, isFamily_single h a⟩]) (isFamily_single h' _)
  mul {U V W} hU hV h {p q r} hr :=
    LinearMap.mk₂ R (fun a b => P.prod (isFamily_pair hU hV h hr a b))
      (fun a a' b => (P.isLinearMap [] [⟨V, q, b⟩] fun a => isFamily_pair hU hV h hr a b).1 a a')
      (fun c a b => (P.isLinearMap [] [⟨V, q, b⟩] fun a => isFamily_pair hU hV h hr a b).2 c a)
      (fun a b b' => (P.isLinearMap [⟨U, p, a⟩] [] fun b => isFamily_pair hU hV h hr a b).1 b b')
      (fun c a b => (P.isLinearMap [⟨U, p, a⟩] [] fun b => isFamily_pair hU hV h hr a b).2 c b)
  one := P.prod isFamily_nil
  d_mul {U V W} hU hV h {p q r} hr a b := by
    refine (P.d_prod (isFamily_pair hU hV h hr a b)).trans ((Fin.sum_univ_two _).trans ?_)
    refine congrArg₂ (· + ·) ((congrArg (· • _) Int.negOnePow_zero).trans (one_smul _ _)) ?_
    exact congrArg (fun n : ℤ => n.negOnePow • _) (add_zero p)
  extend_mul {U V W W'} hU hV h hW {p q r} hr a b :=
    P.prod_prod (M := [⟨_, W, r, isFamily_pair hU hV h hr a b⟩]) (isFamily_single hW _)
  mul_extend {U' U V' V W} hU' hV' hU hV h {p q r} hr a b :=
    P.prod_prod (M := [⟨_, U, p, isFamily_single hU' a⟩, ⟨_, V, q, isFamily_single hV' b⟩])
      (isFamily_pair hU hV h hr _ _)
  mul_comm {U V W} hU hV h {p q r} hr a b := P.prod_swap (L := []) (isFamily_pair hU hV h hr a b)
  mul_assoc {U V W S S' T} hU hV hUV hV' hW hVW hS hWT hSW hUT hS' hUS' {p q r pq qr t} hpq hqr ht
      a b c := by
    have h1 := P.prod_prod (M := [⟨_, S, pq, isFamily_pair hU hV hUV hpq a b⟩,
      ⟨_, W, r, isFamily_single le_rfl c⟩]) (isFamily_pair hS hWT hSW ht _ _)
    have h2 := P.prod_prod (M := [⟨_, U, p, isFamily_single le_rfl a⟩,
      ⟨_, S', qr, isFamily_pair hV' hW hVW hqr b c⟩]) (isFamily_pair hUT hS' hUS'
        (show p + qr = t by omega) _ _)
    exact (congrArg (fun z => P.prod (isFamily_pair hS hWT hSW ht _ z))
      (P.prod_single ⟨W, r, c⟩ _).symm).trans (h1.trans (h2.symm.trans
        (congrArg (fun z => P.prod (isFamily_pair hUT hS' hUS' (show p + qr = t by omega) z _))
          (P.prod_single ⟨U, p, a⟩ _))))
  one_mul {U W} hU {p} a := by
    have h1 := P.prod_prod (M := [⟨_, ⊥, 0, isFamily_nil⟩, ⟨_, U, p, isFamily_single le_rfl a⟩])
      (isFamily_pair bot_le hU disjoint_bot_left (zero_add p) _ _)
    exact (congrArg (fun z => P.prod (isFamily_pair bot_le hU disjoint_bot_left (zero_add p) _ z))
      (P.prod_single ⟨U, p, a⟩ _).symm).trans h1

end FiniteProducts

/-! ### The finite products of a prefactorization algebra -/

/-- The union of the opens of a family. -/
def union (L : List (Element A)) : Opens X :=
  L.foldr (fun a S => a.support ⊔ S) ⊥

theorem le_union (ha : a ∈ L) : a.support ≤ union L := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_sup_left
    · exact (ih ha).trans le_sup_right

theorem union_le (h : ∀ a ∈ L, a.support ≤ W) : union L ≤ W := by
  induction L with
  | nil => exact bot_le
  | cons b L ih => exact sup_le (h b (by simp)) (ih fun a ha => h a (by simp [ha]))

theorem disjoint_union (h : ∀ a ∈ L, Disjoint U a.support) : Disjoint U (union L) := by
  induction L with
  | nil => exact disjoint_bot_right
  | cons b L ih => exact disjoint_sup_right.2 ⟨h b (by simp), ih fun a ha => h a (by simp [ha])⟩

theorem IsFamily.tail (h : IsFamily (a :: L) W r) :
    IsFamily L (union L) (L.map Element.deg).sum :=
  ⟨(List.pairwise_cons.1 h.pairwise).2, fun _ => le_union, rfl⟩

theorem IsFamily.disjoint_tail (h : IsFamily (a :: L) W r) : Disjoint a.support (union L) :=
  disjoint_union (List.pairwise_cons.1 h.pairwise).1

variable (F : PrefactorizationAlgebra.{v} R X)

/-- The product of a family, formed from the right. -/
noncomputable def listProd : ∀ {L : List (Element F.obj)} {W : Opens X} {r : ℤ},
    IsFamily L W r → (F.obj W).X r
  | [], _, r, h => (F.extend bot_le).f r (((F.obj ⊥).XIsoOfEq h.sum_deg).hom F.one)
  | a :: _, _, _, h => F.mul (h.le a (by simp)) (union_le fun b hb => h.le b (by simp [hb]))
      h.disjoint_tail (by simpa using h.sum_deg) a.val (listProd h.tail)

variable {F} {L L' : List (Element F.obj)} {a b : Element F.obj} {S S' : Opens X}

theorem extend_listProd (h : IsFamily L V r) (hW : V ≤ W) (h' : IsFamily L W r) :
    (F.extend hW).f r (F.listProd h) = F.listProd h' := by
  cases L with
  | nil =>
    rw [listProd, listProd, ← F.extend_trans bot_le hW]
    rfl
  | cons a L =>
    rw [listProd, listProd]
    exact F.extend_mul _ _ _ _ _ _ _

theorem listProd_cons (h : IsFamily (a :: L) W r) (hL : IsFamily L S q) (hS : S ≤ W)
    (hd : Disjoint a.support S) (hr : a.deg + q = r) :
    F.listProd h = F.mul (h.le a (by simp)) hS hd hr a.val (F.listProd hL) := by
  obtain rfl := hL.sum_deg
  have h0 : a.val = (F.extend (le_refl a.support)).f a.deg a.val := by simp [F.extend_refl]
  rw [listProd, ← extend_listProd h.tail (union_le hL.le) hL]
  conv_rhs => rw [h0]
  exact (F.mul_extend (le_refl a.support) (union_le hL.le) (h.le a (by simp)) hS hd hr _ _).symm

/-- The product of one element is its extension. -/
theorem listProd_single {x : (F.obj U).X p} (hU : U ≤ W) (h : IsFamily [⟨U, p, x⟩] W p) :
    F.listProd h = (F.extend hU).f p x := by
  rw [listProd_cons h (isFamily_nil (W := ⊥)) bot_le disjoint_bot_right (add_zero p), F.mul_comm,
    mul_zero, Int.negOnePow_zero, one_smul]
  have h1 : F.listProd (isFamily_nil (W := ⊥)) = F.one := by
    rw [listProd, F.extend_refl]
    rfl
  rw [h1]
  exact F.one_mul hU x

/-- The product of two elements. -/
theorem listProd_pair {x : (F.obj U).X p} {y : (F.obj V).X q} (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) (hr : p + q = r) (h : IsFamily [⟨U, p, x⟩, ⟨V, q, y⟩] W r) :
    F.listProd h = F.mul hU hV hd hr x y := by
  rw [listProd_cons h (isFamily_single le_rfl y) hV hd hr, listProd_single le_rfl, F.extend_refl]
  rfl

/-- The product of two families is that of their products. -/
theorem listProd_append (h : IsFamily (L ++ L') W r) (hL : IsFamily L S p)
    (hL' : IsFamily L' S' q) (hS : S ≤ W) (hS' : S' ≤ W) (hd : Disjoint S S') (hr : p + q = r) :
    F.listProd h = F.mul hS hS' hd hr (F.listProd hL) (F.listProd hL') := by
  induction L generalizing W r S p with
  | nil =>
    obtain rfl : p = 0 := hL.sum_deg.symm
    obtain rfl : q = r := (zero_add q).symm.trans hr
    have h1 : F.listProd hL = (F.extend bot_le).f 0 F.one := by rw [listProd]; rfl
    have h2 : F.listProd hL' = (F.extend le_rfl).f q (F.listProd hL') := by simp [F.extend_refl]
    rw [h1, h2, F.mul_extend bot_le le_rfl hS hS' hd hr, F.one_mul]
    exact (extend_listProd hL' hS' h).symm
  | cons a L ih =>
    have hT : IsFamily (L ++ L') (union L ⊔ S') ((L.map Element.deg).sum + q) := by
      refine ⟨(List.pairwise_cons.1 h.pairwise).2, fun x hx => ?_, by simp [hL'.sum_deg]⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact (le_union hx).trans le_sup_left
      · exact (hL'.le x hx).trans le_sup_right
    have hLS : union L ≤ S := union_le fun x hx => hL.le x (by simp [hx])
    have ha : a.support ≤ S := hL.le a (by simp)
    have hp : a.deg + (L.map Element.deg).sum = p := by simpa using hL.sum_deg
    rw [listProd_cons h hT (sup_le (hLS.trans hS) hS')
      (disjoint_sup_right.2 ⟨hL.disjoint_tail, hd.mono_left ha⟩) (by omega),
      ih hT hL.tail le_sup_left le_sup_right (hd.mono_left hLS) rfl,
      listProd_cons hL hL.tail hLS hL.disjoint_tail hp]
    exact (F.mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- **The products are compatible**: the product of the products of families is that of all. -/
theorem listProd_listProd {M : List (Family F.obj)}
    (h : IsFamily (M.map fun m => ⟨m.support, m.deg, F.listProd m.isFamily⟩) W r) :
    F.listProd h = F.listProd h.flatten := by
  induction M generalizing W r with
  | nil => rfl
  | cons m M ih =>
    rw [listProd_cons h h.tail (union_le fun x hx => h.le x (by simp [hx])) h.disjoint_tail
      (by simpa using h.sum_deg), ih h.tail]
    exact (listProd_append h.flatten m.isFamily h.tail.flatten _ _ _ _).symm

/-- **The products are symmetric** with the sign of Koszul. -/
theorem listProd_swap (h : IsFamily (L ++ a :: b :: L') W r) :
    F.listProd h = (a.deg * b.deg).negOnePow • F.listProd h.swap := by
  induction L generalizing W r with
  | nil =>
    have hd := List.pairwise_cons.1 h.pairwise
    have hd' := List.pairwise_cons.1 hd.2
    have hab : IsFamily [a, b] (a.support ⊔ b.support) (a.deg + b.deg) :=
      isFamily_pair le_sup_left le_sup_right (hd.1 b (by simp)) rfl a.val b.val
    have hba : IsFamily [b, a] (a.support ⊔ b.support) (a.deg + b.deg) :=
      isFamily_pair le_sup_right le_sup_left (hd.1 b (by simp)).symm (add_comm _ _) b.val a.val
    have hL := IsFamily.tail (IsFamily.mk hd.2 (fun x hx => h.le x (by simp [hx])) rfl)
    have hS : a.support ⊔ b.support ≤ W := sup_le (h.le a (by simp)) (h.le b (by simp))
    have hS' : union L' ≤ W := union_le fun x hx => h.le x (by simp [hx])
    have hD : Disjoint (a.support ⊔ b.support) (union L') := disjoint_sup_left.2
      ⟨disjoint_union fun x hx => hd.1 x (by simp [hx]), disjoint_union hd'.1⟩
    have hr : a.deg + b.deg + (L'.map Element.deg).sum = r := by
      have := h.sum_deg
      simp at this
      omega
    have e1 := listProd_append (L := [a, b]) h hab hL hS hS' hD hr
    have e2 := listProd_append (L := [b, a]) h.swap hba hL hS hS' hD hr
    have e3 : F.listProd hab = (a.deg * b.deg).negOnePow • F.listProd hba := by
      rw [listProd_pair le_sup_left le_sup_right (hd.1 b (by simp)) rfl hab,
        listProd_pair le_sup_right le_sup_left (hd.1 b (by simp)).symm (add_comm _ _) hba]
      exact F.mul_comm _ _ _ _ _ _
    refine e1.trans (Eq.trans ?_ (congrArg _ e2.symm))
    rw [e3, Units.smul_def, Units.smul_def, map_zsmul, LinearMap.smul_apply]
  | cons c L ih =>
    have hS := union_le fun x (hx : x ∈ L ++ a :: b :: L') => h.le x (by simp at hx ⊢; tauto)
    have hr : c.deg + ((L ++ a :: b :: L').map Element.deg).sum = r := by
      simpa using h.sum_deg
    have e1 := listProd_cons h (IsFamily.tail h) hS (IsFamily.disjoint_tail h) hr
    have e2 := listProd_cons h.swap (IsFamily.tail h).swap hS (IsFamily.disjoint_tail h) hr
    refine e1.trans (Eq.trans ?_ (congrArg _ e2.symm))
    rw [ih (IsFamily.tail h), Units.smul_def, Units.smul_def, map_zsmul]

/-- The products are linear in every factor. -/
theorem exists_linearMap_listProd (L L' : List (Element F.obj)) (U W : Opens X) (p r : ℤ) :
    ∃ f : (F.obj U).X p →ₗ[R] (F.obj W).X r,
      ∀ x (h : IsFamily (L ++ ⟨U, p, x⟩ :: L') W r), F.listProd h = f x := by
  by_cases hv : IsFamily (L ++ ⟨U, p, (0 : (F.obj U).X p)⟩ :: L') W r
  swap
  · exact ⟨0, fun x h => (hv (h.of_support_eq (by simp) (by simpa using h.sum_deg))).elim⟩
  induction L generalizing W r with
  | nil =>
    refine ⟨(F.mul (hv.le ⟨U, p, 0⟩ (by simp)) (union_le fun x hx => hv.le x (by simp [hx]))
      (IsFamily.disjoint_tail hv) (by simpa using hv.sum_deg)).flip
        (F.listProd (IsFamily.tail hv)), fun x h => ?_⟩
    exact listProd_cons h (IsFamily.tail hv) _ _ _
  | cons c L ih =>
    obtain ⟨f, hf⟩ := ih _ _ (IsFamily.tail hv)
    refine ⟨(F.mul (hv.le c (by simp)) (union_le fun x (hx : x ∈ L ++ _) => hv.le x (by
      simp at hx ⊢; tauto)) (IsFamily.disjoint_tail hv) (by simpa using hv.sum_deg) c.val).comp f,
        fun x h => ?_⟩
    have hx : IsFamily (L ++ ⟨U, p, x⟩ :: L') (union (L ++ ⟨U, p, (0 : (F.obj U).X p)⟩ :: L'))
        ((L ++ ⟨U, p, (0 : (F.obj U).X p)⟩ :: L').map Element.deg).sum :=
      (IsFamily.tail hv).of_support_eq (by simp) (by simp)
    rw [LinearMap.comp_apply, ← hf x hx]
    exact listProd_cons h hx _ _ _

/-- The products are chain maps. -/
theorem d_listProd (h : IsFamily L W r) : (F.obj W).d r (r + 1) (F.listProd h) =
    ∑ i : Fin L.length, ((L.take i).map Element.deg).sum.negOnePow • F.listProd (h.modify i) := by
  induction L generalizing W r with
  | nil =>
    obtain rfl : r = 0 := h.sum_deg.symm
    have h1 : F.listProd h = (F.extend bot_le).f 0 F.one := by rw [listProd]; rfl
    have h2 := ConcreteCategory.congr_hom ((F.extend (bot_le (a := W))).comm 0 (0 + 1)) F.one
    have h3 : (F.obj ⊥).d 0 (0 + 1) F.one = 0 := F.d_one
    rw [h1]
    refine h2.trans ((congrArg ((F.extend (bot_le (a := W))).f (0 + 1)) h3).trans ?_)
    simp
  | cons a L ih =>
    have hS := union_le fun x (hx : x ∈ L) => h.le x (by simp [hx])
    have hr : a.deg + (L.map Element.deg).sum = r := by simpa using h.sum_deg
    rw [listProd_cons h h.tail hS h.disjoint_tail hr, F.d_mul]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans ?_ ((congrArg (· • _) Int.negOnePow_zero).trans (one_smul _ _)).symm
      exact (listProd_cons (h.modify (0 : Fin (L.length + 1))) h.tail hS h.disjoint_tail _).symm
    · rw [ih h.tail, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := listProd_cons (h.modify i.succ) (h.tail.modify i) hS h.disjoint_tail
        (show a.deg + ((L.map Element.deg).sum + 1) = r + 1 by omega)
      have h2 : (((a :: L).take i.succ).map Element.deg).sum =
          a.deg + ((L.take i).map Element.deg).sum := by simp
      rw [h2, Int.negOnePow_add, Units.smul_def, Units.smul_def, Units.smul_def, map_zsmul,
        smul_smul, Units.val_mul]
      exact congrArg _ h1.symm

/-- The finite products of a prefactorization algebra. -/
noncomputable def finiteProducts (F : PrefactorizationAlgebra.{v} R X) : FiniteProducts F.obj where
  prod := F.listProd
  exists_linearMap := exists_linearMap_listProd
  d_prod := d_listProd
  prod_swap := listProd_swap
  prod_prod := listProd_listProd
  prod_single a h := by
    refine (listProd_single le_rfl h).trans ?_
    rw [F.extend_refl]
    rfl

theorem toAlgebra_finiteProducts (F : PrefactorizationAlgebra.{v} R X) :
    F.finiteProducts.toAlgebra = F := by
  have he : ∀ {U W : Opens X} (h : U ≤ W), F.finiteProducts.toAlgebra.extend h = F.extend h := by
    intro U W h
    ext p a
    exact listProd_single (F := F) h (isFamily_single h a)
  have hm : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r), F.finiteProducts.toAlgebra.mul hU hV h hr = F.mul hU hV h hr := by
    intro U V W hU hV h p q r hr
    ext a b
    exact listProd_pair (F := F) hU hV h hr (isFamily_pair hU hV h hr a b)
  have ho : F.finiteProducts.toAlgebra.one = F.one := by
    show F.listProd isFamily_nil = F.one
    rw [listProd, F.extend_refl]
    rfl
  cases F
  refine (PrefactorizationAlgebra.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_, heq_of_eq ?_, heq_of_eq ho⟩
  · exact funext fun U => funext fun W => funext he
  · exact funext fun U => funext fun V => funext fun W => funext fun hU => funext fun hV =>
      funext fun h => funext fun p => funext fun q => funext fun r => funext fun hr => hm hU hV h hr

/-- Finite products are determined by those of at most two factors. -/
theorem toAlgebra_injective : Function.Injective (FiniteProducts.toAlgebra (A := A)) := by
  intro P Q h
  have hm : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r) (a : (A U).X p) (b : (A V).X q),
      P.prod (isFamily_pair hU hV h hr a b) = Q.prod (isFamily_pair hU hV h hr a b) := by
    unfold FiniteProducts.toAlgebra at h
    injection h with h0 he hm ho
    intro U V W hU hV h p q r hr a b
    exact congr($hm hU hV h hr a b)
  have he : ∀ {U W : Opens X} (h : U ≤ W) {p : ℤ} (a : (A U).X p),
      P.prod (isFamily_single h a) = Q.prod (isFamily_single h a) := by
    unfold FiniteProducts.toAlgebra at h
    injection h with h0 he hm ho
    intro U W h p a
    exact ConcreteCategory.congr_hom (congr(HomologicalComplex.Hom.f ($he h) p)) a
  have ho : P.prod isFamily_nil = Q.prod (isFamily_nil (W := ⊥)) := by
    unfold FiniteProducts.toAlgebra at h
    injection h
  have key : ∀ {L : List (Element A)} {W : Opens X} {r : ℤ} (h : IsFamily L W r),
      P.prod h = Q.prod h := by
    intro L W r h
    induction L generalizing W r with
    | nil =>
      obtain rfl : r = 0 := h.sum_deg.symm
      have h1 := P.prod_prod (W := W) (M := [⟨[], ⊥, 0, isFamily_nil⟩]) (isFamily_single bot_le _)
      have h2 := Q.prod_prod (W := W) (M := [⟨[], ⊥, 0, isFamily_nil⟩]) (isFamily_single bot_le _)
      exact h1.symm.trans ((he bot_le _).trans (Eq.trans (by rw [ho]) h2))
    | cons a L ih =>
      have hS : union L ≤ W := union_le fun x hx => h.le x (by simp [hx])
      have hr : a.deg + (L.map Element.deg).sum = r := by simpa using h.sum_deg
      have key (P : FiniteProducts A) : P.prod h = P.prod (isFamily_pair (h.le a (by simp)) hS
          h.disjoint_tail hr a.val (P.prod h.tail)) := by
        have h1 := P.prod_prod (W := W)
          (M := [⟨[a], a.support, a.deg, isFamily_single le_rfl a.val⟩, ⟨L, union L, _, h.tail⟩])
          (isFamily_pair (h.le a (by simp)) hS h.disjoint_tail hr _ _)
        have h2 : ∀ {L' : List (Element A)} (h' : IsFamily L' W r), a :: L = L' →
            P.prod h = P.prod h' := by
          rintro _ _ rfl
          rfl
        exact (h2 _ (by simp)).trans (h1.symm.trans (congrArg (fun z => P.prod (isFamily_pair
          (h.le a (by simp)) hS h.disjoint_tail hr z _)) (P.prod_single a _)))
      rw [key P, key Q, ih h.tail]
      exact hm (h.le a (by simp)) hS h.disjoint_tail hr _ _
  cases P
  cases Q
  congr
  exact funext fun L => funext fun W => funext fun r => funext key

/-- **Prefactorization algebras are those of the source**: every prefactorization algebra comes
from exactly one system of products of all finite families. -/
theorem existsUnique_finiteProducts (F : PrefactorizationAlgebra.{v} R X) :
    ∃! P : FiniteProducts F.obj, P.toAlgebra = F :=
  ⟨F.finiteProducts, F.toAlgebra_finiteProducts, fun _ h =>
    toAlgebra_injective (h.trans F.toAlgebra_finiteProducts.symm)⟩

/-- The products of that system are the products `PrefactorizationAlgebra.prod`. -/
theorem finiteProducts_prod {k : ℕ} {U : Fin k → Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, (F.obj (U i)).X (p i)) (h' : IsFamily (List.ofFn fun i => ⟨U i, p i, a i⟩) W r) :
    F.finiteProducts.prod h' = F.prod U hU h hr a := by
  suffices ∀ {L : List (Element F.obj)} (_ : L = List.ofFn fun i => ⟨U i, p i, a i⟩)
      (h' : IsFamily L W r), F.listProd h' = F.prod U hU h hr a from this rfl h'
  clear h'
  induction k generalizing W r with
  | zero =>
    intro L e h'
    obtain rfl : L = [] := by simpa using e
    rw [listProd, prod]
    rfl
  | succ k ih =>
    intro L e h'
    rw [List.ofFn_succ] at e
    subst e
    have hL : IsFamily (List.ofFn fun i : Fin k => (⟨U i.succ, p i.succ, a i.succ⟩ : Element F.obj))
        (⨆ i : Fin k, U i.succ) (∑ i : Fin k, p i.succ) := by
      refine ⟨(List.pairwise_cons.1 h'.pairwise).2, fun x hx => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact le_iSup (fun i : Fin k => U i.succ) i
      · rw [List.map_ofFn, List.sum_ofFn]
        rfl
    rw [prod.eq_def]
    refine (listProd_cons h' hL (iSup_le fun i => hU i.succ)
      (disjoint_iSup_iff.2 fun i => h (Fin.succ_ne_zero i).symm)
        ((Fin.sum_univ_succ p).symm.trans hr)).trans (congrArg _ ?_)
    exact ih _ _ _ _ rfl hL

end PrefactorizationAlgebra
