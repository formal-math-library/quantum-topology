import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type elliptic `E₇` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value has an unbounded class.
-/

namespace Cluster.Quiv

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, -1]`. -/
def extTreeNineEllipticPart1 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [3, 4, 5, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 2, 6, 9] [1, 2] 3 0)
      (.big [1, 2, 3, 4, 6, 9] [1, 2, 3, 4] 5 0)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [5, 3, 1, 4, 2] 6 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 6, 9] [4, 3, 2, 0, 6, 1, 6] 5 1)
          (.big [1, 2, 3, 4, 6, 9] [3, 4, 1, 2, 0, 5] 4 0)
          (.big [1, 2, 3, 4, 6, 7, 8, 9] [7, 3, 1, 5, 4, 2] 6 0)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [2, 8, 9] [0, 2, 1] 2 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [3, 6, 4, 2, 1] 5 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [1, 4, 3, 2, 6] 5 0)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.big [1, 2, 3, 4, 6, 9] [1, 2, 3, 5] 4 0)
      (.big [1, 2, 6, 9] [1, 3] 2 0))
    (.big [3, 4, 5, 9] [3, 1, 2] 1 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, -1]` is correct. -/
theorem check_extTreeNineEllipticPart1 :
    extTreeNineEllipticPart1.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0, -1]`. -/
def extTreeNineEllipticPart2 : ExtTree :=
  .branch
    (.big [1, 2, 6, 9] [1, 2] 3 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [1, 2, 6, 7, 9] [1, 2, 3] 4 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [1, 2, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
        (.big [1, 2, 5, 6, 9] [2, 1, 3, 4, 0] 4 2)
        (.big [1, 2, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [1, 2, 6, 7, 9] [1, 2, 4] 3 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [1, 2, 6, 7, 8, 9] [1, 3, 4, 2, 5, 0] 5 3)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 4, 7, 2, 8, 0, 6, 1, 3] 8 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 9] [6, 4, 3, 2, 5, 1, 0, 7] 6 1)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9] [8, 6, 3, 1, 4, 5, 2] 7 0)
        (.big [5, 8, 9] [2, 1] 2 0))
      (.branch
        (.big [2, 8, 9] [0, 2, 1] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 9] [4, 2, 7, 1, 3, 5] 6 0)
        (.big [1, 2, 6, 7, 8, 9] [5, 1, 3, 2, 3, 0] 4 2)
        (.big [5, 7, 8, 9] [1, 3, 2] 3 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [5, 7, 9] [2, 1] 2 0))
    (.branch
      (.big [2, 7, 9] [0, 2, 1] 2 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [2, 7, 8, 9] [0, 2, 3, 1] 3 0)
        (.big [0, 2, 5, 6, 9] [1, 0, 3, 4, 1] 4 2)
        (.big [5, 7, 8, 9] [1, 2, 3, 1] 3 0)
        (.big [7, 8, 9] [2] 1 0))
      (.big [1, 2, 6, 7, 9] [1, 4, 2, 0] 3 2)
      (.big [1, 2, 6, 7, 9] [1, 2, 4] 3 0)
      (.big [6, 7, 9] [0] 2 1))
    (.big [1, 2, 6, 9] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0, -1]` is correct. -/
theorem check_extTreeNineEllipticPart2 :
    extTreeNineEllipticPart2.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0, 0]`. -/
def extTreeNineEllipticPart3 : ExtTree :=
  .branch
    (.big [1, 2, 6, 9] [1, 2] 3 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [1, 2, 6, 7, 9] [1, 2, 3] 4 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [1, 2, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
        (.big [1, 2, 3, 6, 9] [1, 2, 3, 0, 4] 2 0)
        (.big [1, 2, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [1, 2, 6, 7, 9] [1, 2, 4] 3 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [1, 2, 3, 6, 7, 9] [1, 4, 3, 2, 0, 5] 2 0)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 6, 7, 8, 9] [4, 6, 3, 5, 2, 1, 0, 7] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 7, 3, 0, 3, 6, 2, 9, 1, 3, 2, 8, 5, 4, 7] 3 1)
        (.big [1, 2, 3, 4, 6, 7, 8, 9] [5, 7, 3, 2, 1, 4, 0, 6] 2 0)
        (.big [2, 8, 9] [2, 1] 2 0))
      (.branch
        (.big [2, 8, 9] [0, 2, 1] 2 0)
        (.big [1, 2, 3, 4, 6, 7, 9] [3, 1, 2, 4, 6, 0, 5] 2 0)
        (.big [1, 2, 6, 7, 8, 9] [1, 5, 3, 1, 2, 0, 4] 3 0)
        (.big [2, 7, 8, 9] [1, 3, 2] 3 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [2, 7, 9] [2, 1] 2 0))
    (.branch
      (.big [2, 7, 9] [0, 2, 1] 2 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [2, 7, 8, 9] [0, 2, 3, 1] 3 0)
        (.big [0, 1, 2, 3, 6, 9] [3, 2, 4, 1, 5, 4] 5 0)
        (.big [2, 7, 8, 9] [1, 2, 3, 1] 3 0)
        (.big [7, 8, 9] [2] 1 0))
      (.big [1, 2, 6, 7, 9] [1, 4, 2, 0] 3 2)
      (.big [1, 2, 6, 7, 9] [1, 2, 4] 3 0)
      (.big [6, 7, 9] [0] 2 1))
    (.big [1, 2, 6, 9] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart3 :
    extTreeNineEllipticPart3.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0, 1]`. -/
def extTreeNineEllipticPart4 : ExtTree :=
  .branch
    (.big [1, 2, 6, 9] [1, 2] 3 0)
    (.big [1, 2, 5, 6, 9] [1, 3, 4, 0] 4 2)
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 9] [6, 7, 5, 3, 1, 2] 4 0)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9] [8, 3, 6, 2, 7, 5, 1] 4 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [7, 4, 8, 3, 2, 6, 5, 1, 0] 5 3)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9] [8, 6, 3, 7, 4, 1, 5, 2] 8 0)
        (.big [2, 8, 9] [2, 1] 2 0))
      (.branch
        (.big [5, 8, 9] [2, 1] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 9] [7, 3, 5, 4, 6, 2, 1] 7 0)
        (.big [1, 2, 6, 7, 8, 9] [2, 5, 3, 0, 1, 3] 4 1)
        (.big [2, 7, 8, 9] [1, 3, 2] 3 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [2, 7, 9] [2, 1] 2 0))
    (.branch
      (.big [5, 7, 9] [2, 1] 2 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [5, 7, 8, 9] [2, 3, 1] 3 0)
        (.big [0, 2, 5, 6, 9] [4, 3, 2, 1, 0] 2 1)
        (.big [2, 7, 8, 9] [1, 2, 3, 1] 3 0)
        (.big [7, 8, 9] [2] 1 0))
      (.big [1, 2, 6, 7, 9] [1, 4, 2, 0] 3 2)
      (.big [1, 2, 6, 7, 9] [1, 2, 4] 3 0)
      (.big [6, 7, 9] [0] 2 1))
    (.big [1, 2, 6, 9] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0, 1]` is correct. -/
theorem check_extTreeNineEllipticPart4 :
    extTreeNineEllipticPart4.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0]`. -/
def extTreeNineEllipticPart5 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    extTreeNineEllipticPart2
    extTreeNineEllipticPart3
    extTreeNineEllipticPart4
    (.big [2, 5, 9] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart5 :
    extTreeNineEllipticPart5.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart2
    check_extTreeNineEllipticPart3
    check_extTreeNineEllipticPart4
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 1]`. -/
def extTreeNineEllipticPart6 : ExtTree :=
  .branch
    (.big [2, 5, 9] [0, 2, 1] 2 0)
    (.branch
      (.big [1, 2, 6, 9] [1, 2] 3 0)
      (.big [1, 2, 3, 4, 6, 9] [1, 2, 4, 5] 3 0)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [5, 6, 4, 1, 2] 3 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 8, 9] [2, 6, 7, 1, 4, 5] 3 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [5, 2, 1, 4, 6, 0, 3] 4 0)
          (.big [1, 2, 3, 4, 6, 9] [5, 4, 2, 1, 0, 3] 4 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [1, 2, 4, 6, 7, 9] [5, 3, 1, 4, 0, 4] 2 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [6, 3, 5, 2, 1, 4] 6 0)
          (.big [5, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [4, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [4, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 2, 5, 6, 9] [1, 0, 3, 4, 1] 4 2)
          (.big [5, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.big [1, 2, 6, 7, 9] [1, 4, 2, 0] 3 2)
        (.big [1, 2, 6, 7, 9] [1, 2, 4] 3 0)
        (.big [6, 7, 9] [0] 2 1))
      (.big [1, 2, 6, 9] [1, 3] 2 0))
    (.big [1, 2, 3, 4, 5, 9] [1, 2, 5, 3, 0] 4 3)
    (.big [2, 4, 5, 9] [1, 3, 2] 3 0)
    (.big [4, 5, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 1]` is correct. -/
theorem check_extTreeNineEllipticPart6 :
    extTreeNineEllipticPart6.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0]`. -/
def extTreeNineEllipticPart7 : ExtTree :=
  .branch
    (.big [3, 4, 9] [1, 2] 1 0)
    extTreeNineEllipticPart1
    extTreeNineEllipticPart5
    extTreeNineEllipticPart6
    (.big [2, 4, 9] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0]` is correct. -/
theorem check_extTreeNineEllipticPart7 :
    extTreeNineEllipticPart7.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart1
    check_extTreeNineEllipticPart5
    check_extTreeNineEllipticPart6
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 1]`. -/
def extTreeNineEllipticPart8 : ExtTree :=
  .branch
    (.big [2, 4, 9] [0, 2, 1] 2 0)
    (.branch
      (.big [4, 5, 9] [1] 2 0)
      (.big [2, 4, 5, 9] [0, 2, 3, 1] 3 0)
      (.branch
        (.big [1, 2, 6, 9] [1, 2] 3 0)
        (.big [1, 2, 3, 6, 9] [1, 3, 4] 2 0)
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.big [1, 2, 3, 6, 7, 9] [1, 3, 4, 5] 2 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 3, 8, 9] [1, 0, 2, 4, 1] 4 3)
            (.big [0, 1, 2, 3, 6, 7, 9] [5, 2, 6, 3, 4, 1] 3 0)
            (.big [0, 1, 2, 3, 6, 9] [5, 3, 2, 4, 0] 2 1)
            (.big [4, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [3, 8, 9] [2, 1] 2 0)
            (.big [0, 2, 3, 8, 9] [1, 0, 2, 4, 1] 4 3)
            (.big [1, 2, 3, 6, 7, 9] [5, 4, 2, 1, 3] 5 0)
            (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [4, 7, 9] [2, 1] 2 0))
        (.big [0, 2, 3, 6, 9] [2, 3, 4] 1 0)
        (.big [1, 2, 6, 9] [1, 3] 2 0))
      (.big [2, 4, 5, 9] [1, 2, 3, 1] 3 0)
      (.big [4, 5, 9] [2] 1 0))
    (.big [1, 2, 3, 4, 9] [1, 4, 2, 0] 3 2)
    (.big [1, 2, 3, 4, 9] [1, 2, 4] 3 0)
    (.big [3, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 1]` is correct. -/
theorem check_extTreeNineEllipticPart8 :
    extTreeNineEllipticPart8.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]`. -/
def extTreeNineEllipticPart9 : ExtTree :=
  .branch
    (.big [1, 2, 3, 9] [1, 2] 3 0)
    (.branch
      (.big [3, 4, 9] [1] 2 0)
      (.big [1, 2, 3, 4, 9] [1, 2, 3] 4 0)
      (.big [1, 2, 3, 4, 9] [1, 2, 3, 0, 4] 3 0)
      (.big [1, 2, 3, 4, 9] [1, 2, 4] 3 0)
      (.big [3, 4, 9] [2] 1 0))
    extTreeNineEllipticPart7
    extTreeNineEllipticPart8
    (.big [1, 2, 3, 9] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]` is correct. -/
theorem check_extTreeNineEllipticPart9 :
    extTreeNineEllipticPart9.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeNineEllipticPart7
    check_extTreeNineEllipticPart8
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]`. -/
def extTreeNineEllipticPart10 : ExtTree :=
  .branch
    (.big [3, 4, 9] [1] 2 0)
    (.big [1, 3, 4, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [3, 4, 5, 9] [1, 2] 3 0)
      (.big [1, 3, 4, 5, 9] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [1, 3, 6, 9] [1, 2] 3 0)
        (.branch
          (.big [6, 7, 9] [1] 2 0)
          (.big [1, 3, 6, 7, 9] [1, 2, 3] 4 0)
          (.branch
            (.big [6, 7, 8, 9] [1, 2] 3 0)
            (.big [1, 3, 6, 7, 8, 9] [1, 2, 3, 4] 5 0)
            (.big [1, 2, 3, 6, 9] [1, 2, 3, 0, 4] 1 0)
            (.big [1, 3, 6, 7, 8, 9] [1, 2, 3, 5] 4 0)
            (.big [6, 7, 8, 9] [1, 3] 2 0))
          (.big [1, 3, 6, 7, 9] [1, 2, 4] 3 0)
          (.big [6, 7, 9] [2] 1 0))
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 6, 7, 9] [4, 2, 1, 3, 0, 5] 1 0)
            (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
            (.big [7, 8, 9] [2] 1 0))
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 1, 3, 4, 8, 9] [2, 5, 3, 1, 4, 2, 0] 4 2)
            (.big [0, 1, 3, 4, 5, 7, 9] [5, 3, 2, 4, 1, 0, 6, 3] 6 2)
            (.big [0, 1, 3, 4, 5, 7, 9] [6, 2, 5, 0, 1, 3, 6] 4 3)
            (.big [3, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [3, 8, 9] [0, 2, 1] 2 0)
            (.big [1, 3, 4, 6, 7, 9] [1, 5, 3, 2, 0, 4] 2 0)
            (.big [1, 2, 3, 6, 7, 8, 9] [4, 2, 3, 1, 6, 0, 5] 1 0)
            (.big [3, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [3, 7, 9] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 9] [0, 2, 1] 2 0)
          (.branch
            (.big [7, 8, 9] [1] 2 0)
            (.big [3, 7, 8, 9] [0, 2, 3, 1] 3 0)
            (.big [1, 2, 3, 6, 9] [1, 2, 4, 0, 3] 1 0)
            (.big [3, 7, 8, 9] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 9] [2] 1 0))
          (.big [1, 3, 6, 7, 9] [1, 4, 2, 0] 3 2)
          (.big [1, 3, 6, 7, 9] [1, 2, 4] 3 0)
          (.big [6, 7, 9] [0] 2 1))
        (.big [1, 3, 6, 9] [1, 3] 2 0))
      (.big [1, 3, 4, 5, 9] [2, 4, 1, 3] 1 0)
      (.big [3, 4, 5, 9] [1, 3] 2 0))
    (.big [1, 3, 4, 9] [3, 1, 2] 1 0)
    (.big [3, 4, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]` is correct. -/
theorem check_extTreeNineEllipticPart10 :
    extTreeNineEllipticPart10.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]`. -/
def extTreeNineEllipticPart11 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [3, 4, 5, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [1, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [1, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [1, 3, 4, 5, 6, 9] [2, 4, 5, 0, 1, 5] 3 1)
          (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 3, 4, 6, 7, 8, 9] [4, 2, 1, 6, 0, 3, 6] 5 3)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 3, 4, 5, 6, 7, 8, 9] [2, 5, 6, 7, 1, 4, 0, 3, 7] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 9] [3, 6, 2, 1, 0, 5, 4, 7, 1, 2, 0, 2, 1] 6 0)
          (.big [0, 1, 3, 4, 5, 8, 9] [3, 6, 2, 5, 1, 0, 4, 6] 4 2)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [0, 2, 1] 2 0)
          (.big [1, 3, 4, 5, 6, 7, 9] [2, 1, 6, 4, 5, 0, 5] 3 0)
          (.big [1, 3, 4, 6, 7, 8, 9] [3, 4, 2, 6, 1, 0, 5] 4 0)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [4, 7, 9] [0, 2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [4, 7, 8, 9] [0, 2, 3, 1] 3 0)
          (.big [1, 2, 3, 4, 6, 9] [3, 5, 1, 2, 0, 4] 1 0)
          (.big [4, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [1, 3, 4, 6, 7, 9] [2, 5, 1, 3, 0] 4 3)
          (.big [1, 3, 4, 6, 7, 9] [1, 5, 2, 3, 0] 4 3)
          (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
        (.big [6, 7, 9] [0] 2 1))
      (.big [0, 6, 9] [1, 2] 1 0))
    (.big [3, 4, 5, 9] [3, 1, 2] 1 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeNineEllipticPart11 :
    extTreeNineEllipticPart11.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, -1]`. -/
def extTreeNineEllipticPart12 : ExtTree :=
  .branch
    (.big [1, 6, 9] [1, 2] 1 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [1, 6, 7, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [1, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 9] [1, 5, 2, 4, 3, 0, 6] 1 0)
        (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 3, 7, 1, 4, 0, 6, 7] 4 0)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 6, 5, 1, 7, 2, 0, 3, 0, 8] 3 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [8, 4, 1, 8, 9, 7, 9, 3, 6, 2, 5, 4, 3, 0, 8, 1, 7, 3, 9, 4, 0, 5, 7, 5] 7 6)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [9, 7, 2, 6, 0, 4, 5, 8, 3, 6] 3 1)
        (.big [5, 8, 9] [2, 1] 2 0))
      (.branch
        (.big [5, 8, 9] [0, 2, 1] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 9] [4, 1, 5, 2, 3, 0, 7, 6, 0] 7 1)
        (.big [1, 3, 4, 5, 6, 7, 8, 9] [5, 4, 7, 2, 3, 1, 0, 5, 6] 4 0)
        (.big [5, 7, 8, 9] [1, 3, 2] 3 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [5, 7, 9] [2, 1] 2 0))
    (.branch
      (.big [5, 7, 9] [0, 2, 1] 2 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [5, 7, 8, 9] [0, 2, 3, 1] 3 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 9] [5, 3, 4, 3, 7, 2, 6, 1] 6 0)
        (.big [5, 7, 8, 9] [1, 2, 3, 1] 3 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 5, 6, 7, 9] [3, 0, 5, 4, 2, 1] 5 4)
        (.big [0, 1, 2, 5, 6, 7, 9] [4, 0, 2, 1, 6, 5] 6 3)
        (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
        (.big [6, 7, 8, 9] [0, 1] 3 2))
      (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
      (.big [6, 7, 9] [0] 2 1))
    (.big [0, 6, 9] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeNineEllipticPart12 :
    extTreeNineEllipticPart12.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0]`. -/
def extTreeNineEllipticPart13 : ExtTree :=
  .branch
    (.big [1, 6, 9] [1, 2] 1 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [1, 6, 7, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [1, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
        (.big [0, 1, 4, 6, 7, 8, 9] [2, 6, 3, 4, 0, 1, 6, 5] 6 4)
        (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [1, 2, 3, 4, 6, 7, 8, 9] [5, 3, 4, 1, 0, 7, 6, 2, 1, 0, 3] 2 1)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 4, 3, 0, 9, 6, 0, 4, 8, 0, 9, 2, 5, 7, 0, 3, 4, 1, 8, 0, 1] 6 0)
        (.zero)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 4, 3, 5, 9, 2, 0, 6, 4, 5, 1, 8, 0, 5, 7, 1, 9, 0, 5, 2, 3, 6, 1] 6 0)
        (.big [7, 8, 9] [0, 1, 2] 1 0))
      (.branch
        (.big [0, 1, 2, 3, 4, 6, 7, 8, 9] [4, 7, 5, 3, 0, 6, 4, 5, 8, 2, 7, 1, 5, 4] 7 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [8, 2, 6, 4, 3, 8, 7, 6, 1, 6, 4, 5, 2, 7, 5, 9, 8, 3, 5, 0, 3] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9] [5, 6, 3, 0, 1, 8, 2, 6, 0, 4, 7, 6] 7 1)
        (.big [6, 7, 8, 9] [1, 0, 2, 3] 2 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [6, 7, 9] [0, 1, 2] 1 0))
    (.branch
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [7, 8, 9] [1] 2 0)
        (.big [7, 8, 9] [1, 0, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [0, 1, 2, 3, 4, 6, 7, 8, 9] [4, 7, 5, 6, 3, 8, 5, 2, 1, 0, 1] 4 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [2, 4, 6, 5, 3, 5, 7, 0, 1, 9, 4, 0, 3, 7, 2, 1, 4, 8, 1, 4, 6, 9, 5] 8 4)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 6, 9, 2, 3, 1, 8, 0, 7, 1, 9, 5, 4, 7] 6 4)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 9] [5, 2, 0, 1, 3, 6, 7, 0, 5, 0] 5 4)
        (.big [0, 1, 4, 6, 7, 8, 9] [3, 1, 4, 2, 0, 6, 5] 6 4)
        (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
        (.big [6, 7, 8, 9] [0, 1] 3 2))
      (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
      (.big [6, 7, 9] [0] 2 1))
    (.big [0, 6, 9] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart13 :
    extTreeNineEllipticPart13.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 1]`. -/
def extTreeNineEllipticPart14 : ExtTree :=
  .branch
    (.big [1, 6, 9] [1, 2] 1 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [1, 6, 7, 9] [2, 1, 3] 1 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [1, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
        (.big [0, 1, 4, 6, 7, 8, 9] [6, 3, 2, 0, 1, 4, 6] 5 4)
        (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [1, 3, 4, 5, 6, 7, 8, 9] [5, 2, 7, 4, 1, 3, 0, 3] 6 0)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [8, 4, 3, 6, 0, 9, 7, 5, 1, 5] 2 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [4, 7, 5, 6, 1, 5, 3, 1, 9, 8, 5, 3, 4, 7, 0, 2, 9, 4, 5, 2, 6, 8, 7, 2] 8 5)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9] [6, 3, 2, 4, 5, 0, 8, 7, 1, 4] 7 0)
        (.big [5, 8, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [5, 8, 9] [2, 1] 2 0)
        (.big [0, 2, 3, 4, 5, 6, 7, 9] [3, 6, 7, 5, 2, 0, 4, 6, 2, 6] 2 1)
        (.big [0, 1, 4, 5, 6, 7, 8, 9] [5, 2, 7, 4, 1, 0, 2, 3, 6, 5] 7 6)
        (.big [5, 7, 8, 9] [0, 1, 3, 2] 3 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [5, 7, 9] [0, 2, 1] 2 0))
    (.branch
      (.big [5, 7, 9] [2, 1] 2 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [5, 7, 8, 9] [2, 3, 1] 3 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 9] [4, 1, 7, 2, 3, 5, 6, 0, 7] 2 0)
        (.big [5, 7, 8, 9] [2, 1, 3, 2] 3 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 5, 6, 7, 9] [4, 3, 0, 2, 1, 6, 5] 6 3)
        (.big [0, 1, 4, 6, 7, 8, 9] [3, 2, 0, 1, 4, 6] 5 4)
        (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
        (.big [6, 7, 8, 9] [0, 1] 3 2))
      (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
      (.big [6, 7, 9] [0] 2 1))
    (.big [0, 6, 9] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeNineEllipticPart14 :
    extTreeNineEllipticPart14.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]`. -/
def extTreeNineEllipticPart15 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    extTreeNineEllipticPart12
    extTreeNineEllipticPart13
    extTreeNineEllipticPart14
    (.big [4, 5, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart15 :
    extTreeNineEllipticPart15.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart12
    check_extTreeNineEllipticPart13
    check_extTreeNineEllipticPart14
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]`. -/
def extTreeNineEllipticPart16 : ExtTree :=
  .branch
    (.branch
      (.big [5, 6, 9] [0, 2] 1 0)
      (.big [5, 6, 9] [0, 2, 0] 2 1)
      (.branch
        (.big [5, 7, 9] [0, 2] 1 0)
        (.big [5, 7, 9] [0, 2, 0] 2 1)
        (.branch
          (.big [5, 8, 9] [0, 2] 1 0)
          (.big [5, 8, 9] [0, 2, 0] 2 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 4, 2, 6, 3, 9, 4, 0, 5, 1, 0, 8, 9, 5, 0] 5 1)
          (.big [5, 8, 9] [2, 0] 2 1)
          (.big [5, 8, 9] [2] 1 0))
        (.big [5, 7, 9] [2, 0] 2 1)
        (.big [5, 7, 9] [2] 1 0))
      (.big [5, 6, 9] [2, 0] 2 1)
      (.big [5, 6, 9] [2] 1 0))
    (.branch
      (.big [1, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [1, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [1, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 4, 6, 7, 9] [4, 3, 0, 1, 5, 4] 5 2)
          (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [5, 6, 2, 1, 4, 0, 3] 1 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 6, 7, 8, 9] [7, 8, 6, 1, 5, 3, 4, 1, 0, 4] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 3, 2, 1, 4, 6, 9, 5, 0, 1, 2, 9, 5, 8, 7, 3, 5, 2, 9, 1] 6 2)
          (.big [0, 1, 2, 3, 4, 6, 7, 8, 9] [6, 3, 5, 0, 4, 1, 8, 2, 7, 4] 7 1)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [2, 4, 0, 5, 6, 3, 0, 6, 1, 3] 4 1)
          (.big [0, 3, 4, 6, 7, 8, 9] [4, 1, 2, 0, 6, 3, 1, 4, 5] 6 1)
          (.big [5, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [4, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [4, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [1, 2, 3, 4, 6, 9] [2, 4, 0, 5, 3, 4, 3] 4 1)
          (.big [5, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 5, 6, 7, 9] [3, 1, 0, 5, 4] 5 2)
          (.big [0, 1, 6, 7, 8, 9] [2, 3, 5, 0, 1, 3] 4 1)
          (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
        (.big [6, 7, 9] [0] 2 1))
      (.big [0, 6, 9] [1, 2] 1 0))
    (.branch
      (.big [1, 6, 9] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [1, 6, 7, 9] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [1, 6, 7, 8, 9] [2, 3, 1, 4] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 9] [6, 1, 5, 2, 3, 0] 4 3)
          (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 3, 4, 5, 6, 7, 9] [5, 1, 2, 6, 4, 0, 3] 2 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 3, 4, 5, 7, 8, 9] [3, 5, 2, 7, 0, 1, 6, 3, 4] 7 3)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [2, 3, 6, 4, 1, 8, 9, 7, 5, 0, 4, 2, 1] 7 4)
          (.big [0, 1, 3, 4, 5, 6, 7, 8, 9] [3, 6, 2, 8, 0, 1, 5, 4, 3, 7] 8 4)
          (.big [4, 8, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 3, 4, 5, 7, 9] [3, 2, 6, 1, 0, 4, 3, 4] 5 3)
          (.big [1, 3, 4, 5, 6, 7, 9] [6, 5, 2, 1, 3, 4, 0, 6] 3 0)
          (.big [4, 7, 8, 9] [0, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [4, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 3, 4, 5, 6, 9] [4, 2, 1, 5, 0, 2, 0] 3 2)
          (.big [4, 7, 8, 9] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [1, 3, 4, 5, 6, 9] [1, 4, 0, 5, 2, 4] 3 2)
          (.big [0, 1, 4, 6, 7, 9] [3, 0, 2, 1, 5, 4] 5 2)
          (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
        (.big [6, 7, 9] [0] 2 1))
      (.big [0, 6, 9] [1, 2] 1 0))
    (.big [3, 4, 5, 9] [1, 0, 2, 3] 2 0)
    (.big [4, 5, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeNineEllipticPart16 :
    extTreeNineEllipticPart16.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]`. -/
def extTreeNineEllipticPart17 : ExtTree :=
  .branch
    (.big [3, 4, 9] [1, 2] 1 0)
    extTreeNineEllipticPart11
    extTreeNineEllipticPart15
    extTreeNineEllipticPart16
    (.big [3, 4, 9] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart17 :
    extTreeNineEllipticPart17.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart11
    check_extTreeNineEllipticPart15
    check_extTreeNineEllipticPart16
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -1]`. -/
def extTreeNineEllipticPart18 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.branch
      (.big [0, 3, 6, 9] [1, 3] 2 0)
      (.big [4, 5, 6, 9] [1, 0, 3, 0] 3 2)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.big [4, 5, 7, 9] [1, 0, 3, 0] 3 2)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [4, 5, 8, 9] [1, 0, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [3, 7, 5, 6, 4, 8, 2, 1, 0, 8, 7] 6 1)
          (.big [4, 5, 8, 9] [1, 3, 0] 3 2)
          (.big [4, 5, 8, 9] [1, 3] 2 0))
        (.big [4, 5, 7, 9] [1, 3, 0] 3 2)
        (.big [4, 5, 7, 9] [1, 3] 2 0))
      (.big [4, 5, 6, 9] [1, 3, 0] 3 2)
      (.big [0, 3, 6, 9] [1, 2] 3 0))
    (.branch
      (.big [0, 3, 6, 9] [1, 3] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [0, 3, 6, 7, 9] [1, 3, 4] 2 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [0, 3, 6, 7, 8, 9] [1, 3, 4, 5] 2 0)
          (.big [0, 2, 3, 6, 9] [1, 2, 4, 0, 3] 1 0)
          (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 6, 7, 9] [6, 5, 3, 4, 1, 2] 3 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [1, 2, 3, 6, 7, 8, 9] [5, 6, 4, 3, 1, 0, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [7, 2, 3, 6, 5, 4, 0, 8, 5, 7, 1, 8, 0, 4, 1, 9, 3, 1] 8 3)
          (.big [0, 1, 2, 3, 6, 7, 8, 9] [5, 7, 6, 3, 2, 7, 4, 1, 0] 7 3)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [3, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 6, 7, 9] [4, 5, 2, 0, 3, 1, 6, 4] 6 5)
          (.big [0, 3, 6, 7, 8, 9] [3, 1, 5, 2, 0, 4, 3] 5 0)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.branch
        (.big [3, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [3, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 6, 9] [4, 5, 3, 1, 0, 2] 5 4)
          (.big [4, 7, 8, 9] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 3, 6, 8, 9] [1, 2, 4, 0] 4 3)
          (.big [0, 2, 3, 6, 9] [1, 2, 3, 0, 4] 1 0)
          (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
        (.big [6, 7, 9] [0] 2 1))
      (.big [0, 3, 6, 9] [1, 2] 3 0))
    (.branch
      (.big [0, 3, 6, 9] [1, 3] 2 0)
      (.big [4, 5, 6, 9] [0, 1, 3, 0] 3 2)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.big [4, 5, 7, 9] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [4, 5, 8, 9] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [6, 3, 4, 5, 0, 8, 5, 3, 2, 7, 5, 4, 6, 1, 8] 5 1)
          (.big [4, 5, 8, 9] [1, 0, 3, 1] 3 2)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.big [4, 5, 7, 9] [1, 0, 3, 1] 3 2)
        (.big [4, 7, 9] [2, 1] 2 0))
      (.big [4, 5, 6, 9] [1, 0, 3, 1] 3 2)
      (.big [0, 3, 6, 9] [1, 2] 3 0))
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -1]` is correct. -/
theorem check_extTreeNineEllipticPart18 :
    extTreeNineEllipticPart18.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 0]`. -/
def extTreeNineEllipticPart19 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    (.branch
      (.big [0, 3, 6, 9] [1, 3] 2 0)
      (.big [1, 3, 4, 6, 9] [3, 4, 1, 0] 2 1)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 3, 4, 6, 7, 9] [5, 4, 3, 1, 0] 2 1)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 1, 3, 4, 8, 9] [2, 0, 1, 5, 3] 5 4)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [3, 8, 6, 2, 1, 7, 4, 0, 3, 1, 3] 5 1)
          (.big [0, 1, 3, 4, 8, 9] [4, 2, 1, 5, 0, 3, 0, 4] 5 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [3, 8, 9] [2, 1] 2 0)
          (.big [0, 1, 3, 4, 8, 9] [2, 5, 1, 0, 3, 4] 5 3)
          (.big [0, 3, 5, 6, 7, 9] [3, 1, 4, 0, 5, 3] 5 2)
          (.big [5, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 7, 9] [2, 1] 2 0))
      (.big [0, 3, 5, 6, 9] [1, 3, 4, 0] 4 2)
      (.big [0, 3, 6, 9] [1, 2] 3 0))
    (.big [0, 1, 3, 4, 5, 9] [2, 0, 1, 3, 5] 4 3)
    (.big [0, 1, 3, 4, 5, 9] [2, 0, 1, 3] 5 4)
    (.big [3, 4, 5, 9] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 0]` is correct. -/
theorem check_extTreeNineEllipticPart19 :
    extTreeNineEllipticPart19.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]`. -/
def extTreeNineEllipticPart20 : ExtTree :=
  .branch
    (.branch
      (.big [4, 5, 9] [1] 2 0)
      (.big [4, 5, 9] [1] 2 0)
      (.big [4, 5, 9] [1, 0, 2] 1 0)
      (.big [4, 5, 9] [2] 1 0)
      (.big [4, 5, 9] [2] 1 0))
    extTreeNineEllipticPart18
    extTreeNineEllipticPart19
    (.big [0, 1, 3, 4, 9] [2, 0, 1] 4 3)
    (.big [3, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]` is correct. -/
theorem check_extTreeNineEllipticPart20 :
    extTreeNineEllipticPart20.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart18
    check_extTreeNineEllipticPart19
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]`. -/
def extTreeNineEllipticPart21 : ExtTree :=
  .branch
    (.big [1, 3, 9] [1, 2] 1 0)
    extTreeNineEllipticPart10
    extTreeNineEllipticPart17
    extTreeNineEllipticPart20
    (.big [0, 3, 9] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart21 :
    extTreeNineEllipticPart21.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart10
    check_extTreeNineEllipticPart17
    check_extTreeNineEllipticPart20
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, -1]`. -/
def extTreeNineEllipticPart22 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1] 2 0)
    (.big [3, 4, 5, 9] [2, 1, 3] 1 0)
    (.branch
      (.big [0, 2, 6, 9] [1, 3] 2 0)
      (.big [1, 2, 3, 4, 6, 9] [2, 3, 4, 5] 1 0)
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [5, 3, 6, 2, 4] 1 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 8, 9] [3, 5, 2, 0, 1, 0] 4 1)
          (.big [0, 2, 3, 4, 5, 9] [3, 4, 5, 1, 2, 0] 4 2)
          (.big [0, 1, 2, 3, 4, 6, 9] [4, 6, 3, 5, 2, 1] 2 0)
          (.big [4, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [2, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 3, 4, 8, 9] [5, 3, 1, 2, 0, 2] 4 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [2, 6, 4, 3, 1, 0] 5 1)
          (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [4, 7, 9] [2, 1] 2 0))
      (.big [0, 2, 3, 4, 6, 9] [1, 3, 4, 5] 2 0)
      (.big [0, 2, 6, 9] [1, 2] 3 0))
    (.big [3, 4, 5, 9] [3, 1, 2] 1 0)
    (.big [4, 5, 9] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, -1]` is correct. -/
theorem check_extTreeNineEllipticPart22 :
    extTreeNineEllipticPart22.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0, -1]`. -/
def extTreeNineEllipticPart23 : ExtTree :=
  .branch
    (.big [0, 2, 6, 9] [1, 3] 2 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [0, 2, 6, 7, 9] [1, 3, 4] 2 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [0, 2, 6, 7, 8, 9] [1, 3, 4, 5] 2 0)
        (.big [1, 2, 6, 7, 9] [4, 2, 1, 0, 1] 3 0)
        (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [0, 2, 5, 6, 7, 9] [5, 4, 1, 3, 0, 3] 2 0)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 9] [7, 6, 4, 3, 5, 2, 1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 9] [7, 4, 8, 6, 5, 3, 0, 2] 3 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 9] [6, 7, 4, 5, 3, 0, 2] 3 1)
        (.big [5, 8, 9] [2, 1] 2 0))
      (.branch
        (.big [2, 8, 9] [2, 1] 2 0)
        (.big [0, 2, 3, 4, 5, 8, 9] [6, 3, 4, 1, 2, 0, 2] 5 0)
        (.big [1, 2, 5, 6, 7, 8, 9] [6, 4, 1, 2, 3, 5, 6] 2 0)
        (.big [5, 7, 8, 9] [1, 3, 2] 3 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [5, 7, 9] [2, 1] 2 0))
    (.big [0, 2, 5, 6, 9] [1, 3, 4, 0] 4 2)
    (.big [0, 2, 6, 9] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0, -1]` is correct. -/
theorem check_extTreeNineEllipticPart23 :
    extTreeNineEllipticPart23.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0, 0]`. -/
def extTreeNineEllipticPart24 : ExtTree :=
  .branch
    (.big [0, 2, 6, 9] [1, 3] 2 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [0, 2, 6, 7, 9] [1, 3, 4] 2 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [0, 2, 6, 7, 8, 9] [1, 3, 4, 5] 2 0)
        (.big [0, 2, 3, 6, 9] [1, 2, 4, 0, 3] 2 0)
        (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [1, 2, 3, 6, 7, 9] [2, 4, 3, 5, 0, 1] 2 0)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 6, 7, 8, 9] [7, 5, 3, 6, 4, 0, 2] 4 1)
        (.big [0, 2, 3, 4, 5, 6, 7, 8, 9] [3, 6, 5, 1, 0, 8, 2, 1, 6, 4, 5, 0, 2, 0] 7 2)
        (.big [0, 2, 3, 4, 6, 7, 8, 9] [5, 3, 1, 6, 7, 2, 4, 0, 6] 2 0)
        (.big [2, 8, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [2, 8, 9] [2, 1] 2 0)
        (.big [0, 2, 3, 4, 6, 7, 9] [3, 2, 1, 0, 6, 5, 4, 2, 0] 6 5)
        (.big [0, 2, 3, 6, 7, 9] [4, 3, 1, 2, 5, 0, 4] 2 0)
        (.big [2, 7, 8, 9] [0, 1, 3, 2] 3 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [2, 7, 9] [0, 2, 1] 2 0))
    (.branch
      (.big [2, 7, 9] [2, 1] 2 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [2, 7, 8, 9] [2, 3, 1] 3 0)
        (.big [0, 1, 2, 3, 6, 9] [2, 4, 3, 5, 0, 5] 1 0)
        (.big [2, 7, 8, 9] [2, 1, 3, 2] 3 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 2, 6, 8, 9] [1, 2, 4, 0] 4 3)
        (.big [0, 2, 6, 7, 9] [1, 0, 4, 2, 0] 3 2)
        (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
        (.big [6, 7, 8, 9] [0, 1] 3 2))
      (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
      (.big [6, 7, 9] [0] 2 1))
    (.big [0, 2, 6, 9] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart24 :
    extTreeNineEllipticPart24.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0, 1]`. -/
def extTreeNineEllipticPart25 : ExtTree :=
  .branch
    (.big [0, 2, 6, 9] [1, 3] 2 0)
    (.branch
      (.big [6, 7, 9] [1] 2 0)
      (.big [0, 2, 6, 7, 9] [1, 3, 4] 2 0)
      (.branch
        (.big [6, 7, 8, 9] [1, 2] 3 0)
        (.big [0, 2, 6, 7, 8, 9] [1, 3, 4, 5] 2 0)
        (.big [0, 2, 5, 6, 9] [1, 0, 3, 4, 0] 4 2)
        (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 9] [1, 3] 2 0))
      (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
      (.big [6, 7, 9] [2] 1 0))
    (.branch
      (.big [6, 7, 9] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
        (.big [0, 1, 2, 3, 6, 7, 9] [6, 3, 5, 2, 4, 1] 2 0)
        (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 6, 7, 8, 9] [7, 3, 5, 6, 2, 4, 1] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 9] [3, 6, 2, 7, 5, 1, 4, 0, 7] 5 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9] [3, 6, 1, 8, 2, 0, 5, 4, 1] 7 4)
        (.big [2, 8, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [5, 8, 9] [2, 1] 2 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 9] [3, 7, 1, 6, 2, 4, 5] 7 0)
        (.big [0, 2, 3, 6, 7, 9] [4, 2, 1, 5, 3, 0, 4] 2 0)
        (.big [2, 7, 8, 9] [0, 1, 3, 2] 3 0)
        (.big [7, 8, 9] [0] 2 1))
      (.big [2, 7, 9] [0, 2, 1] 2 0))
    (.branch
      (.big [5, 7, 9] [2, 1] 2 0)
      (.branch
        (.big [7, 8, 9] [1] 2 0)
        (.big [5, 7, 8, 9] [2, 3, 1] 3 0)
        (.big [1, 2, 3, 4, 5, 6, 9] [3, 6, 2, 1, 4, 5] 6 0)
        (.big [5, 7, 8, 9] [2, 1, 3, 2] 3 0)
        (.big [7, 8, 9] [2] 1 0))
      (.branch
        (.big [7, 8, 9] [1, 2] 1 0)
        (.big [0, 2, 6, 8, 9] [1, 2, 4, 0] 4 3)
        (.big [0, 2, 6, 7, 9] [1, 0, 4, 2, 0] 3 2)
        (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
        (.big [6, 7, 8, 9] [0, 1] 3 2))
      (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
      (.big [6, 7, 9] [0] 2 1))
    (.big [0, 2, 6, 9] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0, 1]` is correct. -/
theorem check_extTreeNineEllipticPart25 :
    extTreeNineEllipticPart25.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0]`. -/
def extTreeNineEllipticPart26 : ExtTree :=
  .branch
    (.big [4, 5, 9] [1, 2] 1 0)
    extTreeNineEllipticPart23
    extTreeNineEllipticPart24
    extTreeNineEllipticPart25
    (.big [2, 5, 9] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart26 :
    extTreeNineEllipticPart26.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart23
    check_extTreeNineEllipticPart24
    check_extTreeNineEllipticPart25
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 1]`. -/
def extTreeNineEllipticPart27 : ExtTree :=
  .branch
    (.big [2, 5, 9] [2, 1] 2 0)
    (.branch
      (.big [0, 2, 6, 9] [1, 3] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [0, 2, 6, 7, 9] [1, 3, 4] 2 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [0, 2, 6, 7, 8, 9] [1, 3, 4, 5] 2 0)
          (.big [0, 2, 3, 4, 6, 9] [1, 0, 2, 4, 5] 3 0)
          (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 2, 6, 7, 8, 9] [3, 5, 2, 1, 0, 1] 4 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 8, 9] [7, 5, 3, 6, 4, 1, 2] 7 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [5, 6, 4, 3, 2, 1, 0, 6] 4 0)
          (.big [1, 2, 3, 4, 6, 7, 8, 9] [5, 7, 3, 4, 2, 1, 6] 7 0)
          (.big [5, 8, 9] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [6, 4, 2, 1, 5, 3] 6 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [6, 5, 1, 3, 2, 4] 6 0)
          (.big [5, 7, 8, 9] [1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [5, 7, 9] [2, 1] 2 0))
      (.big [0, 2, 5, 6, 9] [1, 3, 4, 0] 4 2)
      (.big [0, 2, 6, 9] [1, 2] 3 0))
    (.branch
      (.big [0, 2, 6, 9] [1, 3] 2 0)
      (.branch
        (.big [6, 7, 9] [1] 2 0)
        (.big [0, 2, 6, 7, 9] [1, 3, 4] 2 0)
        (.branch
          (.big [6, 7, 8, 9] [1, 2] 3 0)
          (.big [0, 2, 6, 7, 8, 9] [1, 3, 4, 5] 2 0)
          (.big [0, 2, 3, 4, 6, 9] [1, 0, 2, 4, 5] 3 0)
          (.big [1, 6, 7, 8, 9] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 9] [1, 3] 2 0))
        (.big [1, 6, 7, 9] [3, 1, 2] 1 0)
        (.big [6, 7, 9] [2] 1 0))
      (.branch
        (.big [6, 7, 9] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [6, 7, 8, 9] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 6, 7, 9] [6, 5, 3, 4, 2, 1] 5 0)
          (.big [6, 7, 8, 9] [3, 1, 2] 1 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 4, 5, 9] [3, 5, 1, 2, 0, 4, 3] 2 0)
          (.big [0, 1, 2, 3, 4, 6, 9] [4, 5, 6, 3, 1, 4, 2, 3] 2 0)
          (.big [0, 2, 3, 4, 8, 9] [1, 3, 5, 2, 4, 0, 3] 5 0)
          (.big [2, 8, 9] [0, 2, 1] 2 0))
        (.branch
          (.big [4, 8, 9] [2, 1] 2 0)
          (.big [0, 2, 3, 4, 5, 9] [3, 5, 2, 4, 1, 0, 3] 2 0)
          (.big [0, 2, 3, 4, 7, 9] [3, 1, 5, 2, 4, 0, 3] 5 0)
          (.big [2, 7, 8, 9] [0, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [0] 2 1))
        (.big [2, 7, 9] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 7, 9] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 9] [1] 2 0)
          (.big [4, 7, 8, 9] [2, 3, 1] 3 0)
          (.big [0, 2, 3, 4, 6, 9] [3, 5, 2, 1, 4] 3 0)
          (.big [4, 7, 8, 9] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 9] [2] 1 0))
        (.branch
          (.big [7, 8, 9] [1, 2] 1 0)
          (.big [0, 2, 6, 8, 9] [1, 2, 4, 0] 4 3)
          (.big [0, 2, 6, 7, 9] [1, 0, 4, 2, 0] 3 2)
          (.big [0, 1, 6, 7, 8, 9] [2, 0, 1, 3] 5 4)
          (.big [6, 7, 8, 9] [0, 1] 3 2))
        (.big [0, 1, 6, 7, 9] [2, 0, 1] 4 3)
        (.big [6, 7, 9] [0] 2 1))
      (.big [0, 2, 6, 9] [1, 2] 3 0))
    (.big [2, 4, 5, 9] [0, 1, 3, 2] 3 0)
    (.big [4, 5, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 1]` is correct. -/
theorem check_extTreeNineEllipticPart27 :
    extTreeNineEllipticPart27.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]`. -/
def extTreeNineEllipticPart28 : ExtTree :=
  .branch
    (.big [3, 4, 9] [1, 2] 1 0)
    extTreeNineEllipticPart22
    extTreeNineEllipticPart26
    extTreeNineEllipticPart27
    (.big [2, 4, 9] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]` is correct. -/
theorem check_extTreeNineEllipticPart28 :
    extTreeNineEllipticPart28.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart22
    check_extTreeNineEllipticPart26
    check_extTreeNineEllipticPart27
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 1]`. -/
def extTreeNineEllipticPart29 : ExtTree :=
  .branch
    (.big [2, 4, 9] [2, 1] 2 0)
    (.branch
      (.big [4, 5, 9] [1] 2 0)
      (.big [2, 4, 5, 9] [2, 3, 1] 3 0)
      (.branch
        (.big [0, 2, 6, 9] [1, 3] 2 0)
        (.big [0, 2, 3, 6, 9] [1, 2, 4] 3 0)
        (.branch
          (.big [6, 7, 9] [1, 2] 1 0)
          (.big [0, 2, 3, 6, 7, 9] [1, 2, 4, 5] 3 0)
          (.branch
            (.big [7, 8, 9] [1, 2] 1 0)
            (.big [0, 2, 3, 8, 9] [1, 2, 4, 0] 4 3)
            (.big [0, 1, 2, 3, 6, 9] [4, 2, 1, 5, 3, 2] 3 0)
            (.big [0, 2, 3, 8, 9] [1, 2, 0, 4, 0] 4 3)
            (.big [4, 8, 9] [2, 1] 2 0))
          (.branch
            (.big [3, 8, 9] [2, 1] 2 0)
            (.big [0, 2, 3, 8, 9] [1, 2, 4, 0] 4 3)
            (.big [0, 2, 3, 6, 7, 9] [4, 5, 3, 2, 1] 4 0)
            (.big [4, 7, 8, 9] [1, 3, 2] 3 0)
            (.big [7, 8, 9] [0] 2 1))
          (.big [4, 7, 9] [2, 1] 2 0))
        (.big [0, 2, 3, 6, 9] [1, 2, 3] 4 0)
        (.big [0, 2, 6, 9] [1, 2] 3 0))
      (.big [2, 4, 5, 9] [2, 1, 3, 2] 3 0)
      (.big [4, 5, 9] [2] 1 0))
    (.big [0, 2, 3, 4, 9] [1, 0, 4, 2, 0] 3 2)
    (.big [0, 1, 3, 4, 9] [2, 0, 1] 4 3)
    (.big [3, 4, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 1]` is correct. -/
theorem check_extTreeNineEllipticPart29 :
    extTreeNineEllipticPart29.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]`. -/
def extTreeNineEllipticPart30 : ExtTree :=
  .branch
    (.big [0, 2, 3, 9] [1, 3] 2 0)
    (.branch
      (.big [3, 4, 9] [1] 2 0)
      (.big [0, 2, 3, 4, 9] [1, 3, 4] 2 0)
      (.big [0, 2, 3, 4, 9] [1, 3, 4, 2, 0] 3 2)
      (.big [1, 3, 4, 9] [3, 1, 2] 1 0)
      (.big [3, 4, 9] [2] 1 0))
    extTreeNineEllipticPart28
    extTreeNineEllipticPart29
    (.big [0, 2, 3, 9] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]` is correct. -/
theorem check_extTreeNineEllipticPart30 :
    extTreeNineEllipticPart30.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeNineEllipticPart28
    check_extTreeNineEllipticPart29
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0]`. -/
def extTreeNineEllipticPart31 : ExtTree :=
  .branch
    (.big [1, 2, 9] [1, 2] 1 0)
    extTreeNineEllipticPart9
    extTreeNineEllipticPart21
    extTreeNineEllipticPart30
    (.big [0, 2, 9] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeNineEllipticPart31 :
    extTreeNineEllipticPart31.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeNineEllipticPart9
    check_extTreeNineEllipticPart21
    check_extTreeNineEllipticPart30
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0]`. -/
def extTreeNineEllipticPart32 : ExtTree :=
  .branch
    (.big [0, 1, 9] [1] 2 0)
    (.big [0, 1, 9] [1, 0] 2 1)
    extTreeNineEllipticPart31
    (.big [0, 1, 9] [0, 1, 0] 2 1)
    (.big [0, 1, 9] [0, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0]` is correct. -/
theorem check_extTreeNineEllipticPart32 :
    extTreeNineEllipticPart32.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeNineEllipticPart31
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1]`. -/
def extTreeNineEllipticPart33 : ExtTree :=
  .branch
    (.big [0, 1, 9] [1] 2 0)
    (.branch
      (.big [1, 2, 9] [1] 2 0)
      (.branch
        (.big [1, 3, 9] [1] 2 0)
        (.big [1, 2, 3, 9] [1, 2] 3 0)
        (.big [0, 1, 2, 3, 9] [2, 3, 0, 4] 2 1)
        (.big [1, 2, 3, 9] [1, 3] 2 0)
        (.big [0, 3, 9] [1] 2 0))
      (.branch
        (.big [1, 3, 9] [1] 2 0)
        (.big [0, 1, 2, 3, 9] [2, 3, 0, 4] 3 1)
        (.branch
          (.big [1, 3, 4, 9] [1, 2] 3 0)
          (.big [1, 2, 3, 4, 9] [1, 2, 3, 0, 4] 1 0)
          (.branch
            (.big [4, 5, 9] [1, 2] 1 0)
            (.branch
              (.big [1, 6, 9] [1] 2 0)
              (.big [0, 1, 2, 3, 6, 9] [2, 3, 4, 5] 1 0)
              (.branch
                (.big [1, 6, 7, 9] [1, 2] 3 0)
                (.branch
                  (.big [7, 8, 9] [1] 2 0)
                  (.big [1, 6, 7, 8, 9] [1, 2, 3] 4 0)
                  (.big [0, 5, 6, 7, 9] [4, 3, 1, 0, 2] 1 0)
                  (.big [1, 6, 7, 8, 9] [1, 2, 4] 3 0)
                  (.big [7, 8, 9] [2] 1 0))
                (.branch
                  (.big [7, 8, 9] [1, 2] 1 0)
                  (.big [1, 2, 6, 7, 8, 9] [4, 1, 3, 2, 0, 5] 1 0)
                  (.big [1, 3, 4, 5, 6, 7, 9] [3, 5, 1, 2, 4, 0, 6] 4 0)
                  (.big [1, 3, 4, 5, 8, 9] [2, 5, 1, 0, 3, 5] 4 3)
                  (.big [5, 8, 9] [2, 1] 2 0))
                (.branch
                  (.big [0, 8, 9] [2, 1] 2 0)
                  (.big [1, 5, 6, 7, 9] [4, 2, 0, 3, 0] 3 1)
                  (.big [1, 6, 7, 8, 9] [1, 4, 2, 0] 3 2)
                  (.big [1, 6, 7, 8, 9] [1, 2, 4] 3 0)
                  (.big [7, 8, 9] [0] 2 1))
                (.big [1, 6, 7, 9] [1, 3] 2 0))
              (.big [0, 5, 6, 9] [2, 3, 0] 3 1)
              (.big [0, 6, 9] [1] 2 0))
            (.branch
              (.big [1, 6, 9] [1] 2 0)
              (.big [0, 1, 2, 3, 6, 9] [2, 3, 4, 5] 1 0)
              (.branch
                (.big [1, 6, 7, 9] [1, 2] 3 0)
                (.branch
                  (.big [7, 8, 9] [1] 2 0)
                  (.big [1, 6, 7, 8, 9] [1, 2, 3] 4 0)
                  (.big [0, 1, 2, 3, 6, 7, 9] [2, 3, 4, 5, 6] 1 0)
                  (.big [1, 6, 7, 8, 9] [1, 2, 4] 3 0)
                  (.big [7, 8, 9] [2] 1 0))
                (.branch
                  (.big [7, 8, 9] [1, 2] 1 0)
                  (.big [0, 2, 6, 7, 8, 9] [5, 3, 1, 4, 0, 2] 1 0)
                  (.big [0, 1, 2, 3, 6, 7, 9] [4, 6, 2, 3, 1, 5, 0, 1] 6 0)
                  (.big [1, 3, 6, 7, 8, 9] [1, 3, 2, 5, 0, 4] 1 0)
                  (.big [1, 8, 9] [2, 1] 2 0))
                (.branch
                  (.big [0, 8, 9] [2, 1] 2 0)
                  (.big [0, 1, 2, 3, 6, 7, 9] [3, 4, 0, 5, 6, 2] 4 1)
                  (.big [1, 6, 7, 8, 9] [1, 4, 2, 0] 3 2)
                  (.big [1, 6, 7, 8, 9] [1, 2, 4] 3 0)
                  (.big [7, 8, 9] [0] 2 1))
                (.big [1, 6, 7, 9] [1, 3] 2 0))
              (.big [0, 1, 2, 3, 6, 9] [2, 3, 4, 5] 1 0)
              (.big [0, 6, 9] [1] 2 0))
            (.branch
              (.big [1, 6, 9] [1] 2 0)
              (.big [1, 5, 6, 9] [2, 3, 0] 3 1)
              (.branch
                (.big [1, 6, 7, 9] [1, 2] 3 0)
                (.big [1, 5, 6, 7, 9] [2, 3, 4, 0] 4 1)
                (.branch
                  (.big [7, 8, 9] [1, 2] 1 0)
                  (.big [1, 3, 4, 5, 8, 9] [5, 1, 2, 0, 3, 0] 4 3)
                  (.big [1, 2, 3, 4, 5, 6, 9] [3, 1, 6, 0, 2, 5, 4] 1 0)
                  (.big [1, 3, 4, 5, 6, 9] [5, 2, 4, 1, 0, 3] 4 0)
                  (.big [1, 8, 9] [2, 1] 2 0))
                (.branch
                  (.big [5, 8, 9] [2, 1] 2 0)
                  (.big [1, 5, 6, 7, 9] [4, 2, 3, 0, 3] 1 0)
                  (.big [1, 6, 7, 8, 9] [1, 4, 2, 0] 3 2)
                  (.big [1, 6, 7, 8, 9] [1, 2, 4] 3 0)
                  (.big [7, 8, 9] [0] 2 1))
                (.big [1, 6, 7, 9] [1, 3] 2 0))
              (.big [0, 1, 2, 3, 6, 9] [2, 3, 4, 5] 1 0)
              (.big [0, 6, 9] [1] 2 0))
            (.big [1, 5, 9] [2, 1] 2 0))
          (.big [1, 2, 3, 4, 9] [1, 2, 4, 0, 3] 1 0)
          (.big [1, 3, 4, 9] [1, 3] 2 0))
        (.big [0, 2, 3, 9] [1, 2, 0, 3] 1 0)
        (.big [0, 3, 9] [1] 2 0))
      (.branch
        (.big [1, 3, 9] [1] 2 0)
        (.big [0, 2, 3, 9] [1, 3] 2 0)
        (.big [0, 2, 3, 9] [1, 2, 0, 3] 2 0)
        (.big [0, 2, 3, 9] [1, 2] 3 0)
        (.big [0, 3, 9] [1] 2 0))
      (.big [0, 2, 9] [1] 2 0))
    (.big [0, 1, 9] [0, 1] 2 0)
    (.big [0, 1, 9] [0] 2 1)
    (.big [0, 1, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1]` is correct. -/
theorem check_extTreeNineEllipticPart33 :
    extTreeNineEllipticPart33.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[2]`. -/
def extTreeNineEllipticPart34 : ExtTree :=
  .branch
    (.branch
      (.big [1, 2, 9] [1] 2 0)
      (.big [1, 2, 9] [1] 2 0)
      (.big [0, 1, 2, 9] [2, 3] 1 0)
      (.big [0, 2, 9] [1] 2 0)
      (.big [0, 2, 9] [1] 2 0))
    (.big [0, 1, 9] [0] 2 1)
    (.big [0, 1, 9] [0] 2 1)
    (.big [0, 1, 9] [0] 2 1)
    (.big [0, 1, 9] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[2]` is correct. -/
theorem check_extTreeNineEllipticPart34 :
    extTreeNineEllipticPart34.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [2] = true :=
  by decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type elliptic `E₇`. -/
def extTreeNineElliptic : ExtTree :=
  .branch
    (.branch
      (.big [0, 1, 9] [1] 2 0)
      (.big [0, 1, 9] [1] 2 0)
      (.big [0, 1, 9] [1, 0] 2 1)
      (.big [0, 1, 9] [2] 1 0)
      (.big [0, 1, 9] [2] 1 0))
    (.branch
      (.big [0, 1, 9] [1] 2 0)
      (.big [0, 1, 9] [1] 2 0)
      (.big [0, 1, 9] [1, 0, 1] 2 0)
      (.big [0, 1, 9] [2] 1 0)
      (.big [0, 1, 9] [2] 1 0))
    extTreeNineEllipticPart32
    extTreeNineEllipticPart33
    extTreeNineEllipticPart34

/-- The certificate for the one-vertex extensions of type elliptic `E₇` is correct. -/
theorem check_extTreeNineElliptic :
    extTreeNineElliptic.check (repRows .ellipticE₇)
      (ExceptionalType.rank .ellipticE₇) [] [] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeNineEllipticPart32
    check_extTreeNineEllipticPart33
    check_extTreeNineEllipticPart34

end Cluster.Quiv
